// 一轮巡检：发现工作区 → 自动维护任务文件 → 按工作区执行器处理。Claude 沿用
// 预热、登记认亲、归属盖印与代次管理；Codex 在 cron 落点后启动 Herdr 终端并
// 发送 prompt，只保存待投与已投落点，不跟踪执行结果。

import fs from 'node:fs';
import path from 'node:path';
import { randomUUID } from 'node:crypto';

import {
  deps,
  packageVersion,
  isPlainObject,
  getOwn,
  setOwn,
} from './internals.mjs';
import {
  FAIL_LIMIT,
  COOLDOWN_SECONDS,
  WARMUP_GRACE_SECONDS,
  WARMUP_WAIT_MS,
  WARMUP_POLL_MS,
  PATROL_LOG_ROTATE_BYTES,
  HEARTBEAT_STALE_FACTOR,
  INTERVAL_SECONDS,
  LEAD_SECONDS,
  HERDR_ANCHOR_CWD,
} from './constants.mjs';
import {
  loadConfig,
  loadState,
  saveState,
  loadHeartbeat,
  saveHeartbeat,
  heartbeatStale,
  isCooling,
} from './config.mjs';
import {
  maintainWorkspace,
  TaskFileChanged,
  taskFileExists,
  groupTasksByKey,
  taskKey,
  taskOwnedBy,
  taskSig,
  tasksNeedMinify,
  readWorkspaceConfig,
  configuredModel,
  configuredExecutor,
} from './tasks.mjs';
import {
  taskWanted,
  taskIsOneshot,
  nextWarmupAfterMs,
  codexDeliverySlot,
} from './cron.mjs';
import { sessionDebugCommand, requireHerdr } from './sessions.mjs';
import { TASK_REL } from './paths.mjs';
import { elapsedZh, pad2, taskSummary, fmtMDHM } from './display.mjs';

// 事件类型 → 轮末汇总里的中文标签。平静轮也会打出「本轮无动作」。
const EVENT_LABELS = [
  ['spawn', '启动'],
  ['deliver', 'Codex 投递'],
  ['recycle', '回收'],
  ['exit', '会话退出'],
  ['stuck', '卡死退休'],
  ['adopt', '接管'],
  ['reown', '过户'],
  ['fail', '启动失败'],
  ['cool', '进入冷却'],
  ['warn', '告警'],
  ['error', '错误'],
];

function bump(stats, kind, delta = 1) {
  if (stats) stats[kind] = (stats[kind] ?? 0) + delta;
}

export function log(msg) {
  const d = new Date();
  deps.print(
    `${d.getFullYear()}-${pad2(d.getMonth() + 1)}-${pad2(d.getDate())} `
    + `${pad2(d.getHours())}:${pad2(d.getMinutes())}:${pad2(d.getSeconds())} ${msg}`,
  );
}

// ---- 巡检互斥锁 ----
// flock 的替代：O_EXCL 创建 + 完整 JSON 锁记录。token 防止释放/清理时误删
// 已被别人替换的文件，pid + 进程启动指纹区分 pid 复用。创建后写记录有极短
// 空窗，所以无效/空文件要等初始化宽限过后才能按 stale 清理。

const RUN_LOCK_INIT_GRACE_MS = 10_000;

function tryCreateLock(lockPath) {
  try {
    return fs.openSync(lockPath, 'wx', 0o600);
  } catch (e) {
    if (e.code === 'EEXIST') return null;
    throw e;
  }
}

// 文本与 stat 一起作为删除前的比对快照：除了内容，inode/mtime 也能识别
// 「删掉旧锁后又恰好建了同样内容的新锁」。随机 token 只能区分已写完记录的
// 持有者，空锁初始化窗口里新旧文件的文本仍然相同。
function readLockSnapshot(lockPath) {
  try {
    return {
      text: fs.readFileSync(lockPath, 'utf-8'),
      stat: fs.statSync(lockPath, { bigint: true }),
    };
  } catch {
    return null;
  }
}

function parseLockRecord(snapshot) {
  let record;
  try {
    record = JSON.parse(snapshot.text);
  } catch {
    return null;
  }
  if (!isPlainObject(record)
      || !Number.isSafeInteger(record.pid) || record.pid <= 0
      || typeof record.token !== 'string' || record.token === '') {
    return null;
  }
  return record;
}

function sameLockSnapshot(a, b) {
  return a.text === b.text
    && a.stat.ino === b.stat.ino
    && a.stat.mtimeNs === b.stat.mtimeNs
    && a.stat.size === b.stat.size;
}

// 只能删除读取时看到的那个文件。比对失败说明别人释放/重建过，宁可本轮不
// 抢锁，也绝不能把新持有者的锁 unlink 掉。
function removeLockSnapshot(lockPath, snapshot) {
  const latest = readLockSnapshot(lockPath);
  if (latest === null || !sameLockSnapshot(snapshot, latest)) return false;
  try {
    fs.unlinkSync(lockPath);
    return true;
  } catch {
    return false;
  }
}

function staleLock(snapshot) {
  const record = parseLockRecord(snapshot);
  if (record === null) {
    // 包含 O_EXCL 成功后、JSON 写完前的空文件。mtime 新于宽限的一律保留。
    return Date.now() - Number(snapshot.stat.mtimeMs) >= RUN_LOCK_INIT_GRACE_MS;
  }
  let living;
  try {
    living = deps.alive(record.pid);
  } catch {
    return false; // 活判读不出时保守保留。
  }
  if (!living) return true;
  // 活 pid 但缺记录指纹，或当前指纹读不出：都无法排除锁主仍在，不能删。
  if (typeof record.procStart !== 'string' || record.procStart === '') return false;
  let currentStart;
  try {
    currentStart = deps.procStartedAt(record.pid);
  } catch {
    return false;
  }
  if (!currentStart) return false;
  return currentStart !== record.procStart;
}

export function acquireRunLock() {
  fs.mkdirSync(deps.paths.dataDir, { recursive: true });
  const lockPath = path.join(deps.paths.dataDir, 'run.lock');
  let procStart;
  try {
    procStart = deps.procStartedAt(process.pid);
  } catch (e) {
    throw new Error('读取当前进程启动指纹失败，不能安全创建巡检锁：'
      + `${e?.message ?? e}`);
  }
  // 无指纹锁一旦被崩溃留下，pid 复用时永远无法安全清理；宁可本轮响亮
  // 失败，也不制造这种永久自锁。
  if (!procStart) {
    throw new Error('未读到当前进程启动指纹，不能安全创建巡检锁；'
      + '请检查 /bin/ps 后重试');
  }
  const token = randomUUID();
  const text = `${JSON.stringify({
    pid: process.pid,
    procStart,
    token,
  })}\n`;
  for (let attempt = 0; attempt < 3; attempt++) {
    const fd = tryCreateLock(lockPath);
    if (fd !== null) {
      try {
        fs.writeFileSync(fd, text);
        fs.fsyncSync(fd);
      } finally {
        fs.closeSync(fd);
      }
      return { lockPath, token };
    }
    const snapshot = readLockSnapshot(lockPath);
    if (snapshot === null) continue; // 持有者恰好释放，直接重试创建。
    if (!staleLock(snapshot)) return null;
    if (!removeLockSnapshot(lockPath, snapshot)) return null;
  }
  return null;
}

export function releaseRunLock(handle) {
  if (!handle?.lockPath || typeof handle.token !== 'string') return;
  const snapshot = readLockSnapshot(handle.lockPath);
  if (snapshot === null) return;
  const record = parseLockRecord(snapshot);
  if (record?.token !== handle.token) return;
  removeLockSnapshot(handle.lockPath, snapshot);
}

// ---- 日志轮转 ----

export function rotatePatrolLogs() {
  // launchd 按路径每次重开文件，轮初改名是安全的：本轮 fd 继续写改名后
  // 的 inode，下轮打开新文件。超阈值才轮转。
  for (const name of ['launchd.out.log', 'launchd.err.log']) {
    const file = path.join(deps.paths.logDir, name);
    try {
      if (fs.existsSync(file)
          && fs.statSync(file).size > PATROL_LOG_ROTATE_BYTES) {
        fs.rmSync(`${file}.1`, { force: true });
        fs.renameSync(file, `${file}.1`);
      }
    } catch {
      // 轮转失败不阻断巡检。
    }
  }
}

// 一个预热 entry 是否已认到登记里的活 claude 会话。
function entryClaimed(ent) {
  return Boolean(ent?.sessionId && ent.claudeProcStart);
}

// 盖印目标三字段（tasks.mjs maintainWorkspace reown 映射的值形状）。
const reownTarget = (ent) => ({
  sessionId: ent.sessionId,
  pid: ent.claudePid,
  procStart: ent.claudeProcStart,
});

// 登记日志把任务、两层进程和 sessionId 串起来；只在首次认亲或身份变化时
// 记录，不能让每轮认亲都刷一条。
function noteClaimed(ws, taskId, ent) {
  deps.log(`已登记 ${ws} 任务 ${taskId}：sessionId=${ent.sessionId}，`
    + `claudePid=${ent.claudePid}，rootPid=${ent.pid}`);
}

// 沿登记快照把一个活根 pid 认成登记里的 claude 后代：认到则回填身份、清零
// 失败计数并返回登记详情，否则返回 null。轮初认亲与轮内等待认亲共用这份回填。
function claimEntry(ent, details, ws) {
  const identity = JSON.stringify(reownTarget(ent));
  const d = deps.claimWarm(details, ws, ent.pid);
  if (!d) return null;
  ent.fails = 0;
  if (d.sessionId && d.procStart) {
    ent.claudePid = d.pid;
    ent.sessionId = d.sessionId;
    ent.claudeProcStart = d.procStart;
  }
  if (entryClaimed(ent) && JSON.stringify(reownTarget(ent)) !== identity) {
    noteClaimed(ws, ent.taskId, ent);
  }
  return d;
}

// 过户日志只使用写入层实际确认的条目，调用方不按请求数量推断。
function noteReowned(ws, result, stats) {
  bump(stats, 'reown', result.reownedTasks.length);
  for (const { taskId, target } of result.reownedTasks) {
    deps.log(`已过户 ${ws} 任务 ${taskId}：sessionId=${target.sessionId}，`
      + `claudePid=${target.pid}；后续只向该会话投递`);
  }
}

// 失败顶限时的统一冷却迁移：置冷却截止、计数、日志。cooldownUntil 之外
// 的条目形状由各调用点按自身语境构造。
function enterCooldown(ent, ws, key, fails, cur, stats) {
  ent.cooldownUntil = cur + COOLDOWN_SECONDS;
  bump(stats, 'cool');
  if (ent.executor === 'codex') {
    deps.log(`冷却 ${ws} 任务 ${key}：Codex 投递连续失败 ${fails} 次，`
      + `暂停重试 ${COOLDOWN_SECONDS / 60} 分钟`);
    return;
  }
  deps.log(`冷却 ${ws} 任务 ${key}：仍有任务需要会话，但预热连续失败 `
    + `${fails} 次，暂停重试 ${COOLDOWN_SECONDS / 60} 分钟`);
}

// Codex 只做到点投递：启动与发送失败留下 pendingSlot 供下轮重试；send 成功
// 记 deliveredSlot，之后不等待回答、不判断执行结果。新落点替换旧终端，任务
// 从文件删除后只停止跟踪并清理状态，不自动关闭存活终端。
function patrolCodexTask({
  ws, key, t, sig, ent, now, previousNow, cur, bucket, stats, note, stopEntry, model,
}) {
  // 一次性任务只有一个落点；已投后不必每轮重新解析并搜索它。
  if (ent?.executor === 'codex' && Number.isSafeInteger(ent.deliveredSlot)
      && taskIsOneshot(t)) return;
  const due = codexDeliverySlot(t, now, previousNow);
  let slotMs = due?.getTime() ?? null;
  if (ent?.executor === 'codex' && Number.isSafeInteger(ent.pendingSlot)
      && (slotMs === null || ent.pendingSlot > slotMs)) {
    slotMs = ent.pendingSlot;
  }
  if (slotMs === null) return;
  if (ent?.executor === 'codex' && (ent.deliveredSlot ?? -Infinity) >= slotMs) return;
  if (ent?.executor === 'codex' && isCooling(ent, cur)) {
    // 冷却期间也可能跨过一个新落点。先保留最新落点，否则心跳前进后只会
    // 重试旧 pendingSlot，违背周期任务只补最近落点的口径。
    ent.pendingSlot = slotMs;
    return;
  }

  if (ent && deps.trackedAlive(ent)) {
    // 停止失败时也要把新落点留在状态里；否则心跳前进后，下一轮就再也看
    // 不到这次落点。保留旧 pid 与终端身份，下轮先继续安全停止，不直接双开。
    ent.executor = 'codex';
    ent.pendingSlot = slotMs;
    const stopped = stopEntry(ent, key, 'recycle',
      `回收 ${ws} 任务 ${key} pid=${ent.pid}：已到新的 Codex 投递落点，`
      + '结束上一代终端');
    if (!stopped) return;
  }

  const fails = ent?.executor === 'codex'
    ? (ent.cooldownUntil ? 0 : (ent.fails ?? 0)) : 0;
  const attempt = setOwn(bucket, key, {
    ws,
    taskId: key,
    sig,
    executor: 'codex',
    pid: null,
    startedAt: cur,
    pendingSlot: slotMs,
    fails,
  });

  if (fails >= FAIL_LIMIT) {
    enterCooldown(attempt, ws, key, fails, cur, stats);
    return;
  }

  // state 可能在启动失败且清理失败后丢失终端身份。Codex 不认领旧终端继续
  // 执行，但也不能直接双开；启动前按机器标签找到它时，先核验并安全停止。
  let orphan = null;
  let orphanQueryFailed = false;
  try {
    orphan = deps.findHerdrOrphan(ws, key);
  } catch (e) {
    // 查询结果不明时不能启动新终端，但也不能中断同工作区的后续任务。
    orphanQueryFailed = true;
    deps.log(`Codex 投递前检查旧终端失败 ${ws} 任务 ${key}：${e?.message ?? e}；`
      + '本轮不启动新终端，保留待投状态');
  }
  if (orphan) {
    Object.assign(attempt, orphan);
    const stopped = stopEntry(attempt, key, 'recycle',
      `回收 ${ws} 任务 ${key} pid=${orphan.pid}：Codex 投递前发现未跟踪的`
      + '同任务终端，先结束它再启动本代');
    if (!stopped) return;
    attempt.pid = null;
    delete attempt.procStart;
    delete attempt.herdr;
  }

  const spawned = orphanQueryFailed
    ? null : deps.spawnCodexSession(ws, key, model, t.prompt);
  if (spawned?.pid == null) {
    attempt.fails = fails + 1;
    if (attempt.fails >= FAIL_LIMIT) {
      enterCooldown(attempt, ws, key, attempt.fails, cur, stats);
    } else {
      note('fail', `Codex 投递失败 ${ws} 任务 ${key}：落点 `
        + `${fmtMDHM(new Date(slotMs))} 尚未完成终端投递`
        + `（连续失败计数 ${attempt.fails}），下轮巡检继续重试`);
    }
    return;
  }

  Object.assign(attempt, {
    pid: spawned.pid,
    procStart: spawned.procStart,
    herdr: spawned.herdr,
    deliveredSlot: slotMs,
    fails: 0,
  });
  delete attempt.pendingSlot;
  note('deliver', `已投递 Codex ${ws} 任务 ${key}：落点 `
    + `${fmtMDHM(new Date(slotMs))}，pid=${spawned.pid}`
    + `${model ? `，模型 ${model}` : ''}，Herdr ${spawned.herdr}；`
    + 'prompt 已写入终端，不跟踪后续执行结果');
}

// 保证一个工作区里每个死主窗口任务都有专属预热，并完成本文件的续期/盖印
// 维护。bucket 是 state[ws]（原地修改）。返回 pending：本轮新启动或认领、
// 尚未认亲的 {ws,key,pid} 列表，cmdRun 据此轮内等待登记并补盖印。
// previousNow 是上一轮成功巡检时刻：Claude 用它只在进入窗口的首轮记录跳过
// 原因，Codex 用它限定本轮新到的周期落点；没有历史时刻时分别按首次进入和
// 当前分钟处理。
export function patrolWorkspace(
  ws, bucket, taskfile, now, leadMs, cur, details, stats,
  previousNow = null,
) {
  const pending = [];
  let tasks = deps.readTasks(ws);
  const note = (kind, msg) => {
    bump(stats, kind);
    deps.log(msg);
  };
  const liveSids = deps.liveSessionIds(details, ws);

  if (tasks === null) {
    // 任务文件读不出：证据太弱，绝不动会话；但不能不吭声——文件还在却读
    // 不出意味着这个目录的定时任务一个都不会执行。文件已消失则是正常竞
    // 态（一次性任务执行完被删），不报。
    if (taskFileExists(ws)) {
      note('warn', `任务文件读不出 ${ws}：格式损坏或不可读，本轮跳过该目录，`
        + `其中 ${TASK_REL} 里的定时任务都不会执行`);
    }
    return [];
  }

  // false 是 stopSession 的「活进程未能安全停止」：不能记回收、删 state
  // 或继续重拉。生产与测试桩都返回严格布尔值。
  const stopEntry = (ent, key, kind, msg) => {
    const stopped = deps.stopSession(ent);
    if (!stopped) {
      note('warn', `无法安全停止 ${ws} 任务 ${key} pid=${ent.pid}：`
        + '记录的进程仍存活；保留跟踪，本轮不删除条目也不另拉会话');
      return false;
    }
    note(kind, msg);
    return true;
  };

  // 任务从任务文件消失（一次性任务触发后由上游移除，或任务被手动删除／清空）
  // 时，一律不自动关闭仍存活的终端，只停止跟踪并从 state 清除条目；只有仍在
  // 文件里的周期任务才会在下一次开始前换代关闭上一代。
  const releaseMissing = (currentKeys, reason) => {
    for (const [key, ent] of Object.entries({ ...bucket })) {
      if (currentKeys.has(key)) continue;
      if (deps.trackedAlive(ent)) {
        deps.log(`停止跟踪 ${ws} 任务 ${key} pid=${ent.pid}：${reason}，`
          + '保留会话运行，不再自动关闭');
      }
      delete bucket[key];
    }
  };

  if (tasks.length === 0) {
    releaseMissing(new Set(), '任务列表已清空');
    return [];
  }

  // 第一步：先维护任务文件（显式周期任务补 permanent、大 id 改小号）。
  // 先改号再进入下面的决策和启动，新周期任务一出生就使用最终小号，不再
  // 需要事后搬移 state、pending 或重贴 Herdr 标签。已脱管但仍存活的旧
  // 终端保留着 cron-up=<id> 标签，只在本轮确实需要改小时查一次 Herdr
  // 排除这些 id，避免新任务撞号误认领。
  const reservedIds = new Set(Object.keys(bucket));
  let canMinify = false;
  if (tasksNeedMinify(tasks)) {
    try {
      for (const terminal of deps.listHerdrTerminals()) {
        if (terminal.kind === 'task' && terminal.cwd === ws && deps.alive(terminal.pid)) {
          reservedIds.add(terminal.taskId);
        }
      }
      canMinify = true;
    } catch (e) {
      note('warn', `改号前检查 Herdr 终端失败 ${ws}：${e?.message ?? e}；`
        + '本轮跳过周期任务 id 改小，避免与已运行终端撞号');
    }
  }
  const beforeGroups = groupTasksByKey(tasks);
  let maintained;
  try {
    maintained = maintainWorkspace(taskfile, {
      minify: canMinify,
      reservedIds: [...reservedIds],
    });
  } catch (e) {
    if (e instanceof TaskFileChanged) {
      note('warn', `维护暂缓 ${ws}：任务文件刚被其他写者改动，`
        + '本轮不覆盖，稍后重试');
      return [];
    }
    throw e;
  }
  if (maintained === null) return [];
  if (maintained.renewed) {
    deps.log(`已续期 ${ws}：${maintained.renewed} 个周期任务标记为 permanent，`
      + '不再受 7 天过期限制');
  }
  if (maintained.minified) {
    deps.log(`已改小 id ${ws}：${maintained.minified} 个周期任务改用文件内空出的`
      + '小号，消除按 id 计算的投递延迟');
    for (const { from, to } of maintained.idChanges) {
      const original = beforeGroups.get(from)?.[0];
      deps.log(`任务改号 ${ws}：${from} → ${to}（${taskSummary(original)}）；`
        + '后续列表、日志与状态使用新 id');
      // 上轮因 Herdr 查询失败等原因跳过改号而残留的非活跃状态（Codex
      // 投递去重／待投标记、冷却或近期失败计数）随新 id 搬移，避免丢状态
      // 或重复投递；存活终端因 Herdr 标签仍为旧 id，交由 releaseMissing 脱管。
      const prev = getOwn(bucket, from);
      if (prev && !getOwn(bucket, to) && !deps.trackedAlive(prev)) {
        setOwn(bucket, to, { ...prev, taskId: to });
        delete bucket[from];
      }
    }
  }
  if (maintained.renewed || maintained.minified) {
    tasks = deps.readTasks(ws);
    if (tasks === null || tasks.length === 0) {
      if (tasks !== null) releaseMissing(new Set(), '任务列表已清空');
      return [];
    }
  }

  const workspaceConfig = readWorkspaceConfig(ws);
  const executor = configuredExecutor(workspaceConfig);
  if (workspaceConfig.error) {
    note('warn', `工作区配置无效：${workspaceConfig.error}；`
      + '修复前不会启动新的会话，已有会话仍照常管理');
  }

  // 与任务文件层共用一份按键分组视图。重复键对应多条任务时，state 与
  // 会话都无法唯一对应到条目：跳过这些组并告警。
  const taskGroups = groupTasksByKey(tasks);
  const missingId = tasks.filter((t) => taskKey(t) === null).length;
  if (missingId > 0) {
    note('warn', `任务缺少有效 id ${ws}：${missingId} 条记录无法唯一对应会话，`
      + '本轮跳过这些条目的维护、预热与盖印；请通过 CronCreate 重建');
  }
  for (const [key, group] of taskGroups) {
    if (group.length < 2) continue;
    note('warn', `任务键重复 ${ws}：${key} 对应 ${group.length} 条任务，`
      + '无法区分各自会话，本轮跳过这些条目的预热与盖印');
  }

  // 第二步：已有 Claude 活会话认亲。认到即回填身份、清零失败计数。本轮
  // 新 spawn 的会话不在轮初快照里，由 cmdRun 的轮内等待补做。
  for (const ent of Object.values(bucket)) {
    if (executor !== 'codex' && ent.executor !== 'codex' && deps.trackedAlive(ent)) {
      claimEntry(ent, details, ws);
    }
  }

  // 第三步：逐任务决策。stamps 收跨轮老条目需要补盖的归属印，循环后合
  // 并写入。内容相同但 id 不同的任务各有自己的键；重复键组直接跳过。
  const stamps = new Map();
  for (const [key, group] of taskGroups) {
    if (group.length !== 1) continue;
    const t = group[0];
    const sig = taskSig(t);
    let ent = getOwn(bucket, key) ?? null;
    // 同一个 ID 被改成新任务时，旧投递标记不能阻止新 prompt；即使当前临时
    // 切到 Claude 也要作废旧 Codex 标记，否则切回 Codex 认不出任务已修改。
    if (ent?.executor === 'codex' && ent.sig && ent.sig !== sig) {
      delete ent.pendingSlot;
      delete ent.deliveredSlot;
    }
    if (ent) ent.sig = sig;

    if (executor === 'codex') {
      patrolCodexTask({
        ws, key, t, sig, ent, now, previousNow, cur, bucket, stats, note, stopEntry,
        model: configuredModel(workspaceConfig),
      });
      continue;
    }

    // Codex 已在上面分支返回，只有 Claude 才计算预热窗口和进入窗口日志条件。
    const wanted = taskWanted(t, now, leadMs);
    // 只在进入窗口的那一轮解释无需新启动的原因；持续处于窗口的高频任务
    // 不能每 5 分钟重复刷同一条跳过日志。
    const enteredWindow = wanted && (previousNow === null
      || !taskWanted(t, previousNow, leadMs));
    // 从 Codex 改回默认执行器时，只回收 cron-up 自己跟踪的旧终端并恢复原有
    // 预热分支；不迁移、停用或重建任何 Claude 任务。工作区配置损坏时不可
    // 误判成切回 Claude，保留原 Codex 终端与投递记录。
    if (ent?.executor === 'codex') {
      if (workspaceConfig.error || !wanted) continue;
      if (deps.trackedAlive(ent)) {
        const stopped = stopEntry(ent, key, 'recycle',
          `回收 ${ws} 任务 ${key} pid=${ent.pid}：工作区已改回 Claude，`
          + '结束 Codex 终端并恢复原有预热');
        if (!stopped) continue;
      }
      delete bucket[key];
      ent = null;
    }

    const ownerIsOurs = deps.trackedAlive(ent)
      && entryClaimed(ent)
      && typeof t.createdBySessionId === 'string'
      && t.createdBySessionId === ent.sessionId;

    // (a) 任务的创建者会话（含用户在终端 --resume 接管的会话）还开着：
    // 任务会投进它，我们不预热、不盖印。ownerIsOurs 除外（归属本就是我
    // 们仍存活的这代预热）。若此前另有预热会话，关掉多余的那条；旧死条
    // 目直接清除，避免之后用户关闭会话时被错算成启动失败。
    if (!ownerIsOurs && deps.creatorSessionAlive(t, liveSids)) {
      if (enteredWindow) {
        deps.log(`不预热 ${ws} 任务 ${key}：原创建者会话仍在线`
          + `（sessionId=${t.createdBySessionId}），沿用该会话，不另拉预热`);
      }
      if (ent && deps.trackedAlive(ent)) {
        if (entryClaimed(ent)) {
          const stopped = stopEntry(ent, key, 'recycle',
            `回收 ${ws} 任务 ${key} pid=${ent.pid}：`
            + '任务创建者会话已在场，结束多余的预热会话');
          if (stopped) delete bucket[key];
        } else if (cur - (ent.startedAt ?? cur) > WARMUP_GRACE_SECONDS) {
          const stopped = stopEntry(ent, key, 'stuck',
            `卡死 ${ws} 任务 ${key} pid=${ent.pid}：`
            + '进程已存活仍未登记会话，已终止；任务的创建者会话仍在场可承接，'
            + '不另拉预热');
          if (stopped) delete bucket[key];
        }
      } else if (ent) {
        delete bucket[key];
      }
      continue;
    }

    // lastFiredAt 只作为本代是否已经投递的代次证据，不代表任务执行成功。
    const firedThisGeneration = Boolean(ent
      && typeof t.lastFiredAt === 'number'
      && t.lastFiredAt > (ent.startedAt ?? 0) * 1000);

    // (b) 周期任务代次替换：上一代触发后一直保留，等到下一次预热窗口再关
    // 旧开新。Herdr 确认上一代已不在 working 即当轮换代；仍在执行时不打
    // 断。下次预热不晚于本代投递时（高频任务没有换代间隙），继续复用。
    // 停旧后不能 continue 等下一轮，必须在同一轮走到下面的 spawn。
    const nextWarmupMs = firedThisGeneration
      ? nextWarmupAfterMs(t, t.lastFiredAt, leadMs) : Infinity;
    if (firedThisGeneration && !workspaceConfig.error
        && deps.trackedAlive(ent) && entryClaimed(ent)
        && nextWarmupMs > t.lastFiredAt
        && now.getTime() >= nextWarmupMs
        && deps.sessionCanRecycle(ent)) {
      const stopped = stopEntry(ent, key, 'recycle',
        `回收 ${ws} 任务 ${key} pid=${ent.pid}：已进入下一次预热窗口，`
        + '上一代已结束，关闭旧会话并换代');
      if (!stopped) continue;
      delete bucket[key];
      ent = null;
    }

    // 此后只服务「死主 + 在预热窗口内」的任务。
    if (!wanted) continue;

    // (c) 卡死退休：根进程活着、超登记宽限仍未认亲——停在信任/授权提
    // 问界面的垃圾进程。杀掉后继续走失败计数/冷却/重拉。
    if (ent && deps.trackedAlive(ent) && !entryClaimed(ent)
        && cur - (ent.startedAt ?? cur) > WARMUP_GRACE_SECONDS) {
      const stopped = stopEntry(ent, key, 'stuck',
        `卡死 ${ws} 任务 ${key} pid=${ent.pid}：`
        + '进程已存活仍未登记会话，已终止'
        + `（排查：${sessionDebugCommand(ent)}）`);
      if (!stopped) continue;
    }

    // 盖印（跨轮老条目）：只给仍存活且已认亲的会话补盖归属印。当轮新
    // spawn 的会话由 cmdRun 的 stampClaimed 补盖，不走这里。
    if (deps.trackedAlive(ent) && entryClaimed(ent)) {
      const target = reownTarget(ent);
      if (!taskOwnedBy(t, target)) stamps.set(key, target);
    }

    // warm 尚未到下一代替换点 / spawning 宽限内：已有会话就不重复启动。
    if (ent && deps.trackedAlive(ent)) {
      if (enteredWindow) {
        deps.log(`复用预热 ${ws} 任务 ${key}：pid=${ent.pid}，`
          + `sessionId=${ent.sessionId ?? '未登记'}；已有存活会话，`
          + '本轮不重复启动');
      }
      continue;
    }

    if (isCooling(ent, cur)) {
      if (enteredWindow) {
        deps.log(`暂不启动 ${ws} 任务 ${key}：预热失败冷却中，剩余 `
          + `${elapsedZh(ent.cooldownUntil - cur)}`);
      }
      continue;
    }

    // 已存在但无效的配置绝不能静默退成默认模型。已有活会话在上面已继续
    // 管理；这里只冻结新启动，且不把这种人为配置问题计入启动失败/冷却。
    if (workspaceConfig.error) {
      if (enteredWindow) {
        deps.log(`不预热 ${ws} 任务 ${key}：工作区配置无效，`
          + '修复前暂停新启动');
      }
      continue;
    }

    // 只有「未完成登记就挂掉的启动尝试」才累计启动失败；已经登记过的
    // 正常会话退出、冷却结束后的重试，或已超出冷却保留窗口的陈旧失败，
    // 都从 0 失败重新开始。
    const staleDeadFails = !ent?.pid
      && (!Number.isFinite(ent?.startedAt)
        || cur - ent.startedAt >= COOLDOWN_SECONDS);
    const fails = (ent?.cooldownUntil || entryClaimed(ent) || staleDeadFails)
      ? 0
      : (ent?.fails ?? 0) + (ent?.pid ? 1 : 0);

    if (fails >= FAIL_LIMIT) {
      const next = setOwn(bucket, key, {
        ...ent,
        ws,
        taskId: key,
        sig,
        pid: null,
        fails,
      });
      enterCooldown(next, ws, key, fails, cur, stats);
      continue;
    }

    // 启动前都先按 Herdr 标签与工作区认领：state 可能丢失，也可能只有上次
    // “已创建终端但身份查询失败”留下的 pid=null 条目。查询失败会抛错并跳过
    // 本次启动，不能把证据不足当成没有孤儿。
    const model = configuredModel(workspaceConfig);
    const adopted = deps.findHerdrOrphan(ws, key);
    const spawned = adopted ?? deps.spawnSession(ws, key, model, taskSummary(t));
    if (spawned?.pid == null) {
      const newFails = fails + 1;
      if (newFails >= FAIL_LIMIT) {
        const next = setOwn(bucket, key, {
          ws, taskId: key, sig, pid: null, startedAt: cur, fails: newFails,
        });
        enterCooldown(next, ws, key, newFails, cur, stats);
        continue;
      }
      setOwn(bucket, key, {
        ws,
        taskId: key,
        sig,
        pid: null,
        startedAt: cur,
        fails: newFails,
      });
      note('fail', `启动失败 ${ws} 任务 ${key}：会话进程没有拉起`
        + `（连续失败计数 ${newFails}）`);
      continue;
    }
    setOwn(bucket, key, {
      ws,
      taskId: key,
      sig,
      pid: spawned.pid,
      startedAt: cur,
      procStart: spawned.procStart,
      fails: adopted ? 0 : fails,
      herdr: spawned.herdr,
    });
    if (adopted) {
      note('adopt', `接管 ${ws} 任务 ${key} pid=${spawned.pid}：state 记录缺失，`
        + `但 Herdr 终端 ${spawned.herdr} 仍带有本任务标签，重新纳入跟踪`);
    } else {
      note('spawn', `已启动 ${ws} 任务 ${key} pid=${spawned.pid}`
        + `${model ? `，模型 ${model}` : ''}，Herdr ${spawned.herdr}`
        + `（连续失败计数 ${fails}）`);
    }
    pending.push({ ws, key, pid: spawned.pid });
  }

  // 第四步：跨轮老条目有待盖印时合并写入；撞乐观锁跳过，下轮再补。
  if (stamps.size > 0) {
    try {
      const stamped = maintainWorkspace(taskfile, {
        reown: stamps,
        minify: false,
      });
      if (stamped?.reowned) noteReowned(ws, stamped, stats);
    } catch (e) {
      if (e instanceof TaskFileChanged) {
        note('warn', `维护暂缓 ${ws}：任务文件刚被其他写者改动，`
          + '本轮不覆盖，稍后重试');
        return pending;
      }
      throw e;
    }
  }

  // 第五步：任务从文件消失后停止跟踪，但不自动关闭存活终端。
  releaseMissing(new Set(taskGroups.keys()), '对应任务已不在任务文件中');
  return pending;
}

// 等待拍数是墙钟帽的派生：假时钟（测试）下墙钟不走，拍数帽单独兜底。
const MAX_WARMUP_POLLS = WARMUP_WAIT_MS / WARMUP_POLL_MS;

// 轮内等待本轮新 spawn/认领的会话完成登记，认亲走与轮初同一个
// claimEntry。这是盖印加速，不是判死：等不到的活会话原样留下，判死只
// 走跨轮 WARMUP_GRACE 路径。先扫后睡——进入时各工作区决策已串行花掉数
// 秒，健康会话可能已登记；任一 pending 认亲或死亡都移出集合，全部移出
// 即提前结束。返回最新登记快照、按 ws 分组的认亲条目（供补盖印）与等
// 待期内死亡的 pending（供退出日志；其 bucket 条目已计失败）与本轮结束
// 仍未登记的 waiting（供诊断日志）。
async function awaitWarmups(pending, state, cur, stats) {
  const claimedByWs = new Map();
  const died = [];
  let details;
  const deadline = Date.now() + WARMUP_WAIT_MS;
  const recognize = () => {
    const rest = [];
    for (const p of pending) {
      const ent = getOwn(state[p.ws], p.key);
      if (!ent || ent.pid !== p.pid) continue;
      if (!deps.trackedAlive(ent)) {
        // 启动即崩的典型窗口：真拉起过却死掉，计一次失败并置空 pid，条
        // 目在冷却窗口内保留、下轮重拉；满三次当轮进冷却。
        // 只打日志丢弃会让 fails 永远从零起，坏掉的环境每轮重拉却永不
        // 冷却。
        ent.fails = (ent.fails ?? 0) + 1;
        ent.pid = null;
        delete ent.procStart;
        if (ent.fails >= FAIL_LIMIT) {
          enterCooldown(ent, p.ws, p.key, ent.fails, cur, stats);
        }
        died.push(p);
        continue;
      }
      if (claimEntry(ent, details, p.ws)) {
        if (!claimedByWs.has(p.ws)) claimedByWs.set(p.ws, []);
        claimedByWs.get(p.ws).push(ent);
      } else {
        rest.push(p);
      }
    }
    pending = rest;
  };
  // 轮初快照拍于决策之前、spawn 尚未发生，认亲必然落空；进入先重扫一
  // 拍再开始睡。之后睡一拍、扫一拍。
  [, details] = await deps.scanSessions();
  recognize();
  for (let polls = 0;
    pending.length > 0 && polls < MAX_WARMUP_POLLS && Date.now() < deadline;
    polls += 1) {
    await deps.sleep(WARMUP_POLL_MS);
    [, details] = await deps.scanSessions();
    recognize();
  }
  return { details, claimedByWs, died, waiting: pending };
}

// 等待期认到亲的会话补盖归属印：claimedByWs 的每个 ent 已是 bucket 条
// 目，taskId 与认亲身份都在上面。无认亲的 ws 不调用、不写盘；撞 mtime 乐
// 观锁或极端竞态（result=null）跳过，下轮再来。
function stampClaimed(claimedByWs, taskfiles, stats) {
  for (const [ws, ents] of claimedByWs) {
    const stamps = new Map();
    for (const ent of ents) {
      if (entryClaimed(ent)) stamps.set(ent.taskId, reownTarget(ent));
    }
    if (stamps.size === 0) continue;
    try {
      const result = maintainWorkspace(taskfiles.get(ws), {
        reown: stamps,
        // 首轮维护已完成改号，补盖阶段只写归属、不再改号。
        minify: false,
      });
      if (result?.reowned) noteReowned(ws, result, stats);
    } catch (e) {
      if (e instanceof TaskFileChanged) {
        bump(stats, 'warn');
        deps.log(`盖印暂缓 ${ws}：任务文件刚被 Claude Code 改动，本轮不覆盖，`
          + '下轮再来');
        continue;
      }
      throw e;
    }
  }
}

// 跑一轮巡检；抢不到锁返回 false。
export async function cmdRun(args) {
  const hc = requireHerdr();
  const lock = deps.acquireRunLock();
  if (lock === null) {
    deps.log('已有一轮巡检在进行，本轮跳过');
    return false;
  }
  // 包一层 stopSession 记下本轮主动结束的 pid：轮末凭它区分「我们回收的」
  // 与「会话自行退出/被外部杀掉的」。hc 路径、同一 pid 的 lstart 在一轮内
  // 不变，分别缓存后避免重复解析 PATH 或重复 spawn ps。finally 全部还原。
  const prevStopSession = deps.stopSession;
  const prevSpawnSession = deps.spawnSession;
  const prevFindHerdr = deps.findHerdr;
  deps.findHerdr = () => hc;
  const stoppedPids = new Set();
  deps.stopSession = (ent) => {
    const stopped = prevStopSession(ent);
    if (stopped && ent?.pid) stoppedPids.add(ent.pid);
    return stopped;
  };
  const prevProcStartedAt = deps.procStartedAt;
  const lstartCache = new Map();
  deps.procStartedAt = (pid) => {
    if (!lstartCache.has(pid)) lstartCache.set(pid, prevProcStartedAt(pid));
    return lstartCache.get(pid);
  };
  try {
    const startedAtMs = Date.now();
    const stats = {};
    deps.rotatePatrolLogs();
    const cfg = loadConfig(args?.config ?? deps.paths.configPath);
    const now = new Date();
    const leadMs = LEAD_SECONDS * 1000;
    const state = loadState();
    const cur = Math.floor(Date.now() / 1000);

    // 轮首心跳：没有这两行，launchd 拉不起巡检（启动脚本失效、node 缺失）
    // 时日志会一片寂静，无法和「平安无事」区分。上轮心跳过老说明中间漏
    // 轮——休眠期间错过的 StartInterval，launchd 醒来只补跑一轮。
    const hb = loadHeartbeat();
    if (heartbeatStale(hb, INTERVAL_SECONDS, cur)) {
      bump(stats, 'warn');
      deps.log(`距上次巡检已 ${elapsedZh(cur - hb.ranAt)}，超过 `
        + `${HEARTBEAT_STALE_FACTOR} 个轮次间隔（${INTERVAL_SECONDS} 秒），`
        + '期间 launchd 可能漏轮（常见于电脑休眠）');
    }
    deps.log(`巡检开始：版本 ${packageVersion()}，扫描根目录 ${cfg.roots.length} 个`);
    if (cfg.roots.length === 0) {
      bump(stats, 'warn');
      deps.log('警告：扫描目录 roots 为空，巡检不会发现任何工作区；'
        + '请检查配置文件或用 cron-up install --roots 指定');
    }

    // 锚点只是新任务会话的命名辅助，不是常驻服务。准备挂在真实 spawn 边界上：
    // 空轮、复用会话、原创建者在线与孤儿认领都不查询、不补建；一轮有多个新
    // 会话也只在首次启动前尝试一次。准备失败仍启动 Claude Code，下次确实需要
    // 新会话时再试。
    let anchorAttempted = false;
    deps.spawnSession = (...args) => {
      if (!anchorAttempted) {
        anchorAttempted = true;
        try {
          const anchor = deps.ensureHerdrAnchor(hc);
          if (anchor) {
            bump(stats, 'spawn');
            deps.log(`已启动 Herdr 命名锚点 ${anchor.herdr}：`
              + `pid=${anchor.pid}，cwd=${HERDR_ANCHOR_CWD}`);
            if (anchor.titleError) {
              bump(stats, 'warn');
              deps.log(`Herdr 命名锚点 ${anchor.herdr} 标题设置失败：`
                + `${anchor.titleError}；锚点继续复用，不影响任务预热`);
            }
          }
        } catch (e) {
          bump(stats, 'warn');
          deps.log(`Herdr 命名锚点准备失败：${e?.message ?? e}；`
            + '新会话仍带固定归组标签，后续需要新会话时重试锚点');
        }
      }
      return prevSpawnSession(...args);
    };

    // 登记轮初读一次（含祖先链快照）：认亲与活创建者判定都靠它。有新
    // spawn 时等待期会重扫，details 随之刷新到最新快照（轮末 kept 判定
    // 与消费者计数都用刷新后的版本）。
    let [registryAlert, details] = await deps.scanSessions();
    if (registryAlert) {
      bump(stats, 'warn');
      deps.log(`告警：${registryAlert}`);
    }

    // 轮初记录上轮末仍存活的条目：活的留到轮末复核；已死但同 sid 仍在
    // 终端（--resume 接管）的不误报退出；其余立即报退出。
    const prevDead = [];
    const prevAlive = [];
    const sidInDetails = (ws, sid) =>
      (details.get(ws) ?? []).some((d) => d.sessionId === sid);
    for (const [ws, bucket] of Object.entries(state)) {
      for (const [taskId, ent] of Object.entries(bucket)) {
        if (!ent.pid) continue;
        const copy = { ...ent };
        if (deps.trackedAlive(copy)) {
          prevAlive.push([ws, taskId, copy]);
        } else if (typeof ent.sessionId === 'string'
          && sidInDetails(ws, ent.sessionId)) {
          // 用户在终端 --resume 接管：不误报退出。
        } else {
          prevDead.push([ws, taskId, copy]);
        }
      }
    }
    const exitLine = (ws, taskId, old) => {
      const base = `会话退出 ${ws} 任务 ${taskId} pid=${old.pid}：`
        + `非巡检主动结束（已存活 ${elapsedZh(cur - (old.startedAt ?? cur))}）`;
      if (old.executor === 'codex') {
        const deliveryState = Number.isSafeInteger(old.pendingSlot)
          ? '仍有落点尚未完成终端投递，后续巡检按待投状态处理'
          : Number.isSafeInteger(old.deliveredSlot)
            ? '该落点此前已完成终端投递，不会因此重复发送'
            : '该落点尚未确认投递，后续巡检按待投状态处理';
        return `${base}；${deliveryState}；历史可用 ${sessionDebugCommand(old)} 查看`;
      }
      if (entryClaimed(old)) {
        return `${base}；该会话此前已完成登记，退出本身不代表任务成功或失败；`
          + '后续是否重新预热仍由任务窗口决定，历史可用 '
          + `${sessionDebugCommand(old)} 查看`;
      }
      return `${base}；会话尚未完成登记，可能启动失败或被外部终止；`
        + `请用 ${sessionDebugCommand(old)} 排查启动过程`;
    };
    for (const [ws, taskId, old] of prevDead) {
      bump(stats, 'exit');
      deps.log(exitLine(ws, taskId, old));
    }

    let found = 0;
    const pendingAll = [];
    const taskfiles = new Map();
    for (const [ws, taskfile] of deps.discover(cfg.roots)) {
      found += 1;
      if (!state[ws]) state[ws] = {};
      taskfiles.set(ws, taskfile);
      // 一个工作区读不动/写不动不能中断整轮：discover 是生成器，抛了会
      // 跳过后面所有工作区。
      try {
        pendingAll.push(...patrolWorkspace(
          ws, state[ws], taskfile, now, leadMs, cur, details, stats,
          hb?.ranAt ? new Date(hb.ranAt * 1000) : null));
      } catch (e) {
        bump(stats, 'error');
        deps.log(`错误 ${ws}：${e.constructor.name}：${e.message}`);
      }
      if (Object.keys(state[ws]).length === 0) delete state[ws];
    }

    // 本轮有新会话拉起才等待：绝大多数轮次 pending 为空，零额外 ps、零睡
    // 眠。认亲后同一轮补盖归属印（否则要等下一轮，提前量就得兜两轮）。
    // 等待只认亲、不判死；等不到的下轮按 WARMUP_GRACE 跨轮处理。
    if (pendingAll.length > 0) {
      try {
        const {
          details: latest, claimedByWs, died, waiting,
        } = await awaitWarmups(pendingAll, state, cur, stats);
        details = latest;
        // 等待期内自然死亡的是本轮新 spawn 的会话，不在轮初 prevAlive 分
        // 组里，单独补一条退出日志，否则启动即崩将完全静默。死亡条目
        // fails≥1，轮末 kept 必保留，此刻仍在 bucket 里（pid 已置空，
        // 用 pending 记的 pid 补回给日志）。
        for (const d of died) {
          bump(stats, 'exit');
          deps.log(exitLine(d.ws, d.key,
            { ...getOwn(state[d.ws], d.key), pid: d.pid }));
        }
        for (const p of waiting) {
          deps.log(`等待登记 ${p.ws} 任务 ${p.key} pid=${p.pid}：本轮等待 `
            + `${WARMUP_WAIT_MS / 1000} 秒后仍未认出会话；保留进程，`
            + '后续巡检继续检查');
        }
        stampClaimed(claimedByWs, taskfiles, stats);
      } catch (e) {
        // 等待或补盖失败不能丢轮末落盘：最坏只是盖印晚一轮，会话进程已
        // 在场，目录调度锁仍兜底。
        bump(stats, 'error');
        deps.log(`等待预热登记出错：${e.constructor.name}：${e.message}`);
      }
    }

    // 轮中死亡复核：轮初活、轮末没气、又不是本轮主动 stop 的。轮初 details
    // 里原本就包含这些已登记会话，必须重扫最新登记才能区分「真的死了」与
    // 「轮中被用户 --resume 接管」，且仅在确实有已登记条目轮中死亡时才扫。
    let freshDetails = null;
    for (const [ws, taskId, old] of prevAlive) {
      if (stoppedPids.has(old.pid)) continue;
      if (deps.trackedAlive(old)) continue;
      if (typeof old.sessionId === 'string') {
        if (freshDetails === null) {
          [, freshDetails] = await deps.scanSessions({ ancestors: false });
        }
        if ((freshDetails.get(ws) ?? []).some((d) => d.sessionId === old.sessionId)) {
          continue;
        }
      }
      bump(stats, 'exit');
      deps.log(exitLine(ws, taskId, old));
    }

    // kept 过滤：保留活会话、冷却中、Codex 投递标记，以及冷却窗口内刚失败
    // 过的计数；其余条目直接清除，不在 state 里留陈年死条目。已死亡条目在
    // 落盘前清掉 pid/procStart，防止下一轮轮初 prevDead 反复重报「会话退出」。
    const kept = {};
    for (const [ws, bucket] of Object.entries(state)) {
      const out = {};
      for (const [taskId, ent] of Object.entries(bucket)) {
        if (deps.trackedAlive(ent)) {
          setOwn(out, taskId, ent);
          continue;
        }
        const hadPid = ent.pid !== null && ent.pid !== undefined;
        if (hadPid && ent.executor !== 'codex'
            && !ent.cooldownUntil && !entryClaimed(ent)) {
          ent.fails = (ent.fails ?? 0) + 1;
        }
        ent.pid = null;
        delete ent.procStart;
        if (isCooling(ent, cur)) {
          setOwn(out, taskId, ent);
          continue;
        }
        // Codex 的投递标记必须在终端退出后继续保留，否则下一轮会把同一落点
        // 当成新任务重复 send。任务仍在文件里时保留；删除任务走前面的脱管。
        if (ent.executor === 'codex'
            && (Number.isSafeInteger(ent.pendingSlot)
              || Number.isSafeInteger(ent.deliveredSlot))) {
          setOwn(out, taskId, ent);
          continue;
        }
        if (!ent.cooldownUntil && (ent.fails ?? 0) > 0
            && Number.isFinite(ent.startedAt)
            && cur - ent.startedAt < COOLDOWN_SECONDS) {
          setOwn(out, taskId, ent);
        }
      }
      if (Object.keys(out).length > 0) setOwn(kept, ws, out);
    }
    saveState(kept);

    // 轮末汇总：一行交代这轮看见了什么、动了什么、花了多久，随后更新心跳。
    const actions = EVENT_LABELS
      .filter(([kind]) => stats[kind])
      .map(([kind, label]) => `${label} ${stats[kind]}`)
      .join('、');
    const durationMs = Date.now() - startedAtMs;
    const durationZh = durationMs < 1000
      ? `${durationMs} 毫秒` : `${(durationMs / 1000).toFixed(1)} 秒`;
    const liveSessionCount = [...details.values()]
      .reduce((sum, list) => sum + list.length, 0);
    deps.log(`巡检结束：发现 ${found} 个工作区，活动 Claude 会话 ${liveSessionCount} `
      + `个；本轮${actions || '无动作'}，耗时 ${durationZh}`);
    saveHeartbeat({ ranAt: cur });
    return true;
  } finally {
    deps.stopSession = prevStopSession;
    deps.spawnSession = prevSpawnSession;
    deps.procStartedAt = prevProcStartedAt;
    deps.findHerdr = prevFindHerdr;
    deps.releaseRunLock(lock);
  }
}

Object.assign(deps, {
  log,
  runPatrol: cmdRun,
  rotatePatrolLogs,
  acquireRunLock,
  releaseRunLock,
});
