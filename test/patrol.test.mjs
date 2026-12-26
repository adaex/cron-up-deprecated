import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';

import {
  acquireRunLock,
  cmdRun,
  patrolWorkspace,
  releaseRunLock,
} from '../src/patrol.mjs';
import { sessionCanRecycle } from '../src/sessions.mjs';
import { taskSig } from '../src/tasks.mjs';
import {
  WARMUP_GRACE_SECONDS,
  FAIL_LIMIT,
  COOLDOWN_SECONDS,
} from '../src/constants.mjs';
import {
  mkTmp,
  mockDeps,
  tmpPaths,
  readJson,
  writeJson,
  writeTaskFile,
  makeTask,
  cronAt,
  scanFrom,
} from '../test-support/helpers.mjs';

// 「现在」锚定测试进程启动时刻（秒）：cron 落点判定走真实日历，需要窗口
// 的用例用 cronAt(偏移) 造落点，远期任务用明确的远 cron。
const T0 = Math.floor(Date.now() / 1000);
const nowAt = (sec = T0) => new Date(sec * 1000);
const LEAD_MS = 360_000;

// 一台完整的 Herdr/登记机器：
//  - spawnSession 分配根 zsh pid 与终端地址，claim() 后登记里才出现 claude；
//  - kill() 结束整代；resume() 模拟用户终端 --resume（根进程死、同 sid 的
//    裸 claude 活，祖先链不再含根进程）；
//  - 外部创建者会话用 userSessions 配置。
async function setupMachine(t, { realDiscover = false } = {}) {
  const tmp = mkTmp(t);
  const deps = mockDeps(t);
  deps.paths = tmpPaths(tmp, {
    statePath: path.join(tmp, 'state.json'),
  });
  const WS = path.join(tmp, 'ws');
  fs.mkdirSync(WS);
  const taskfile = path.join(WS, '.claude', 'scheduled_tasks.json');
  const cfgPath = path.join(tmp, 'config.json');
  writeJson(cfgPath, { roots: [WS] });

  const alive = new Set();
  let nextPid = 1000;
  const spawns = [];
  const byTask = new Map();
  const userSessions = [];
  const resumed = new Map(); // sid → bare claude pid
  const logs = [];
  const patrolLogs = [];
  // 每个任务独立的 spawn 成败/行为钩子。
  const hooks = new Map();

  deps.alive = (p) => alive.has(p);
  deps.procStartedAt = (p) => (alive.has(p) ? `start-${p}` : null);
  deps.spawnSession = (wsArg, taskId, model, name) => {
    logs.push(taskId);
    if (hooks.get(taskId)?.failSpawn) return null;
    const rootPid = nextPid++;
    alive.add(rootPid);
    const rec = {
      ws: wsArg, taskId, model, name, rootPid, herdr: `t${rootPid}`,
      claimed: false, sid: null, claudePid: null,
    };
    spawns.push(rec);
    byTask.set(taskId, rec);
    return { pid: rootPid, procStart: `start-${rootPid}`, herdr: rec.herdr };
  };
  deps.stopSession = (ent) => {
    const rec = spawns.find((r) => r.rootPid === ent.pid);
    alive.delete(ent.pid);
    if (rec && rec.claudePid !== null) alive.delete(rec.claudePid);
    return true;
  };
  deps.acquireRunLock = () => ({ lockPath: null });
  deps.rotatePatrolLogs = () => {};
  deps.log = (msg) => patrolLogs.push(msg);
  // 等待轮询默认不真睡：拍钩子里突变世界（认亲/死亡），复刻 registry 测
  // 试的既有手法。拍号从 1 开始（第 N 拍 = 第 N 次 sleep 后的重扫）。
  let polls = 0;
  const pollHooks = [];
  deps.sleep = async () => {
    polls += 1;
    for (const fn of pollHooks) fn(polls);
  };
  let scanCount = 0;

  function buildDetails() {
    const list = [];
    for (const r of spawns) {
      if (!alive.has(r.rootPid)) continue;
      if (r.claimed && r.claudePid !== null && alive.has(r.claudePid)) {
        list.push({
          pid: r.claudePid,
          sessionId: r.sid,
          procStart: `cstart-${r.claudePid}`,
          ancestors: [r.rootPid, 1],
        });
      }
    }
    for (const u of userSessions) {
      if (alive.has(u.pid)) {
        list.push({
          pid: u.pid, sessionId: u.sid, procStart: `ustart-${u.pid}`,
          ancestors: [1],
        });
      }
    }
    for (const [sid, pid] of resumed) {
      if (alive.has(pid)) {
        list.push({
          pid, sessionId: sid, procStart: `rstart-${pid}`,
          ancestors: [1],
        });
      }
    }
    const details = new Map();
    if (list.length) details.set(WS, list);
    return details;
  }
  deps.scanSessions = async () => {
    scanCount += 1;
    return scanFrom(buildDetails());
  };
  // target 可以是 rec 或返回 rec 的函数（钩子注册往往早于 spawn）。
  const asRec = (target) => (typeof target === 'function' ? target() : target);
  const claimAt = (target, atPoll, sid) => {
    pollHooks.push((p) => {
      if (p === atPoll) claim(asRec(target), sid);
    });
  };
  const killAt = (target, atPoll) => {
    pollHooks.push((p) => {
      if (p === atPoll) kill(asRec(target));
    });
  };

  const claim = (rec, sid = `sid-${rec.rootPid}`) => {
    rec.claimed = true;
    rec.sid = sid;
    rec.claudePid = nextPid++;
    alive.add(rec.claudePid);
    return rec;
  };
  const kill = (rec) => {
    alive.delete(rec.rootPid);
    if (rec.claudePid !== null) alive.delete(rec.claudePid);
  };
  const resume = (rec) => {
    alive.delete(rec.rootPid);
    if (rec.claudePid !== null) alive.delete(rec.claudePid);
    const bare = nextPid++;
    alive.add(bare);
    resumed.set(rec.sid, bare);
    return bare;
  };
  const closeResume = (sid) => {
    const pid = resumed.get(sid);
    if (pid !== undefined) {
      alive.delete(pid);
      resumed.delete(sid);
    }
  };
  const addUser = (sid) => {
    const pid = nextPid++;
    alive.add(pid);
    userSessions.push({ sid, pid });
    return pid;
  };
  const m = {
    tmp, deps, WS, taskfile, cfgPath, alive, spawns, byTask, hooks,
    claim, kill, resume, closeResume, addUser, buildDetails,
    claimAt, killAt,
    polls: () => polls,
    scans: () => scanCount,
    state: () => (fs.existsSync(deps.paths.statePath)
      ? readJson(deps.paths.statePath) : {}),
    spawnLog: logs,
    patrolLogs,
  };
  const busy = new Set();
  deps.sessionCanRecycle = (ent) => !busy.has(ent.taskId);
  m.setBusy = (taskId, active = true) => {
    if (active) busy.add(taskId);
    else busy.delete(taskId);
  };

  if (realDiscover) {
    // 拍号/扫描计数按轮归零：跨轮用例的「第 N 拍」钩子是相对每轮的语义。
    m.patrol = () => {
      polls = 0;
      scanCount = 0;
      return cmdRun({ config: cfgPath });
    };
  } else {
    const bucket = {};
    m.bucket = bucket;
    m.patrol = async (curSec = T0, taskOverride = null, previousNow = null) => {
      if (taskOverride !== null) writeTaskFile(WS, taskOverride);
      return patrolWorkspace(
        WS, bucket, taskfile, nowAt(curSec), LEAD_MS, curSec,
        buildDetails(), null, previousNow);
    };
  }
  return m;
}

async function setupCodexMachine(t, options = {}) {
  const m = await setupMachine(t, options);
  m.codexLog = [];
  m.failCodex = false;
  m.deps.spawnCodexSession = (ws, taskId, model, prompt) => {
    m.codexLog.push({ ws, taskId, model, prompt });
    if (m.failCodex) return null;
    const rootPid = 9000 + m.spawns.length;
    const rec = {
      ws, taskId, prompt, rootPid, herdr: `codex-${rootPid}`,
      claimed: false, sid: null, claudePid: null, executor: 'codex',
    };
    m.alive.add(rootPid);
    m.spawns.push(rec);
    return { pid: rootPid, procStart: `start-${rootPid}`, herdr: rec.herdr };
  };
  m.useCodex = () => writeJson(
    path.join(m.WS, '.claude', 'cron-up.json'), { executor: 'codex' });
  m.useCodex();
  return m;
}

const fileTasks = (m) => readJson(m.taskfile).tasks;
const sidOf = (m, taskId) =>
  fileTasks(m).find((x) => x.id === taskId)?.createdBySessionId;

// ---- 一任务一会话：核心场景 ----

test('Codex workspace bypasses Claude ownership and delivers once at the cron slot', async (t) => {
  const m = await setupCodexMachine(t);
  const task = makeTask({
    id: '00000001', cron: cronAt(0, nowAt(T0)), prompt: 'kaboo 上报，结果发群里',
    createdBySessionId: 'owner-online',
  });
  m.addUser('owner-online');
  writeTaskFile(m.WS, [task]);

  await m.patrol();
  assert.equal(m.spawnLog.length, 0, '即使 Claude 创建者在线也不启动预热');
  assert.deepEqual(m.codexLog.map((x) => x.prompt), ['kaboo 上报，结果发群里']);
  const ent = m.bucket['00000001'];
  assert.equal(ent.executor, 'codex');
  assert.equal(Number.isSafeInteger(ent.deliveredSlot), true);
  assert.equal('pendingSlot' in ent, false);
  assert.equal(fileTasks(m)[0].createdBySessionId, 'owner-online', '不改写 Claude 归属');

  await m.patrol(T0, null, nowAt(T0));
  assert.equal(m.codexLog.length, 1, '同一落点下一轮不重复 send');
});

test('Codex workspace forwards the same configured model as Claude', async (t) => {
  const m = await setupCodexMachine(t);
  writeJson(path.join(m.WS, '.claude', 'cron-up.json'), {
    executor: 'codex', model: 'gpt-test',
  });
  writeTaskFile(m.WS, [makeTask({ cron: cronAt(0, nowAt(T0)), prompt: '模型透传' })]);
  await m.patrol();
  assert.equal(m.codexLog.length, 1);
  assert.equal(m.codexLog[0].model, 'gpt-test');
  assert.ok(m.patrolLogs.some((line) => line.includes('模型 gpt-test')));
});

test('Codex waits for the slot rather than starting in the Claude warmup window', async (t) => {
  const m = await setupCodexMachine(t);
  const task = makeTask({ cron: cronAt(300, nowAt(T0)), prompt: '五分钟后执行' });
  writeTaskFile(m.WS, [task]);

  await m.patrol();
  assert.equal(m.codexLog.length, 0, '预热窗口内不提前启动');
  await m.patrol(T0 + 300, null, nowAt(T0));
  assert.equal(m.codexLog.length, 1);
  assert.equal(m.codexLog[0].prompt, '五分钟后执行');
});

test('Codex next slot recycles the previous terminal without monitoring execution', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ cron: '* * * * *', prompt: '每分钟执行' })]);

  await m.patrol();
  const first = m.spawns[0];
  await m.patrol(T0 + 60, null, nowAt(T0));
  assert.equal(m.codexLog.length, 2);
  assert.equal(m.alive.has(first.rootPid), false, '新落点回收上一代');
  assert.equal(m.alive.has(m.spawns[1].rootPid), true);
});

test('Codex stop failure preserves the new pending slot without opening a second terminal', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ cron: '* * * * *', prompt: '停止失败恢复' })]);
  await m.patrol();
  const originalStop = m.deps.stopSession;
  m.deps.stopSession = () => false;
  await m.patrol(T0 + 60, null, nowAt(T0));
  const pending = m.bucket['00000001'];
  assert.equal(Number.isSafeInteger(pending.pendingSlot), true);
  assert.equal(m.codexLog.length, 1, '旧终端未停止时不另开');

  m.deps.stopSession = originalStop;
  await m.patrol(T0 + 61, null, nowAt(T0 + 60));
  assert.equal(m.codexLog.length, 2);
  assert.equal(m.bucket['00000001'].deliveredSlot, pending.pendingSlot);
});

test('Codex startup failure retains its pending slot for a later patrol', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ cron: cronAt(0, nowAt(T0)), prompt: '失败重试' })]);
  m.failCodex = true;
  await m.patrol();
  const pending = m.bucket['00000001'];
  assert.equal(Number.isSafeInteger(pending.pendingSlot), true);
  assert.equal('deliveredSlot' in pending, false);

  m.failCodex = false;
  await m.patrol(T0 + 300, null, nowAt(T0));
  assert.equal(m.codexLog.length, 2);
  assert.equal(m.bucket['00000001'].deliveredSlot, pending.pendingSlot);
  assert.equal('pendingSlot' in m.bucket['00000001'], false);
});

test('Codex cooldown retains a newer recurring slot instead of retrying the old one', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ cron: '* * * * *', prompt: '冷却期间跨落点' })]);
  m.failCodex = true;
  for (let attempt = 0; attempt < FAIL_LIMIT; attempt += 1) {
    await m.patrol(T0, null, attempt === 0 ? null : nowAt(T0));
  }
  const oldPending = m.bucket['00000001'].pendingSlot;
  assert.equal(m.bucket['00000001'].fails, FAIL_LIMIT);
  assert.ok(m.bucket['00000001'].cooldownUntil > T0 + 60);

  await m.patrol(T0 + 60, null, nowAt(T0));
  assert.ok(m.bucket['00000001'].pendingSlot > oldPending,
    '冷却中也要把待投落点推进到最新周期');
  assert.equal(m.codexLog.length, FAIL_LIMIT, '冷却本身不启动新终端');
});

test('Codex retry stops an untracked matching terminal before opening another', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ cron: cronAt(0, nowAt(T0)), prompt: '孤儿清理' })]);
  const orphanPid = 4242;
  m.alive.add(orphanPid);
  m.deps.findHerdrOrphan = () => (m.alive.has(orphanPid) ? {
    pid: orphanPid, procStart: `start-${orphanPid}`, herdr: 'codex-orphan',
  } : null);
  const originalStop = m.deps.stopSession;
  m.deps.stopSession = () => false;

  await m.patrol();
  assert.equal(m.codexLog.length, 0, '未跟踪终端停不掉时不能直接双开');
  assert.equal(m.bucket['00000001'].pid, orphanPid);
  assert.equal(Number.isSafeInteger(m.bucket['00000001'].pendingSlot), true);

  m.deps.stopSession = originalStop;
  await m.patrol(T0, null, nowAt(T0));
  assert.equal(m.alive.has(orphanPid), false);
  assert.equal(m.codexLog.length, 1, '安全清理后才启动本代');
});

test('Codex orphan lookup failure retries without blocking other tasks', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [
    makeTask({ id: '00000001', cron: cronAt(0, nowAt(T0)), prompt: '第一个任务' }),
    makeTask({ id: '00000002', cron: cronAt(0, nowAt(T0)), prompt: '第二个任务' }),
  ]);
  m.deps.findHerdrOrphan = (ws, taskId) => {
    if (taskId === '00000001') throw new Error('hc ls 暂时失败');
    return null;
  };

  await m.patrol();
  assert.equal(m.bucket['00000001'].fails, 1);
  assert.equal(Number.isSafeInteger(m.bucket['00000001'].pendingSlot), true);
  assert.deepEqual(m.codexLog.map((x) => x.prompt), ['第二个任务'],
    '一个任务的 Herdr 查询失败不能阻断后续任务');
  assert.ok(m.patrolLogs.some((line) => line.includes('hc ls 暂时失败')));

  m.deps.findHerdrOrphan = () => null;
  await m.patrol(T0, null, nowAt(T0));
  assert.deepEqual(m.codexLog.map((x) => x.prompt), ['第二个任务', '第一个任务']);
  assert.equal('pendingSlot' in m.bucket['00000001'], false);
});

test('Codex task edits invalidate delivery markers even while Claude is selected', async (t) => {
  const m = await setupCodexMachine(t);
  const task = makeTask({ cron: cronAt(0, nowAt(T0)), prompt: '修改前 prompt' });
  writeTaskFile(m.WS, [task]);
  await m.patrol();

  writeJson(path.join(m.WS, '.claude', 'cron-up.json'), { executor: 'claude' });
  await m.patrol(T0, [{ ...task, prompt: '修改后 prompt' }]);
  assert.equal(m.bucket['00000001'].executor, 'codex', '尚未到 Claude 预热窗口');
  assert.equal('deliveredSlot' in m.bucket['00000001'], false);

  m.useCodex();
  await m.patrol(T0, null, nowAt(T0));
  assert.deepEqual(m.codexLog.map((x) => x.prompt), ['修改前 prompt', '修改后 prompt']);
});

test('Codex delivered state follows automatic task ID migration', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ id: '554e2879', cron: cronAt(0, nowAt(T0)) })]);
  await m.patrol();
  assert.equal(fileTasks(m)[0].id, '00000001');
  assert.equal(Number.isSafeInteger(m.bucket['00000001'].deliveredSlot), true);
  assert.equal('554e2879' in m.bucket, false);
  await m.patrol(T0, null, nowAt(T0));
  assert.equal(m.codexLog.length, 1);
});

test('Codex terminal stays alive and stops tracking when its task disappears', async (t) => {
  const m = await setupCodexMachine(t);
  writeTaskFile(m.WS, [makeTask({ cron: '* * * * *', prompt: '删除后保留终端' })]);
  await m.patrol();
  const first = m.spawns[0];
  await m.patrol(T0, []);
  assert.equal(m.alive.has(first.rootPid), true, '任务消失不自动关闭存活终端');
  assert.deepEqual(m.bucket, {});
  assert.equal(m.codexLog.length, 1, '任务清空后不重新投递');
  assert.ok(m.patrolLogs.some((l) => l.includes('停止跟踪') && l.includes('保留会话运行')));
});

test('Codex delivered marker survives terminal exit in persisted state', async (t) => {
  const m = await setupCodexMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ cron: '* * * * *', prompt: '状态持久化' })]);
  await m.patrol();
  const first = m.spawns[0];
  m.kill(first);
  m.patrolLogs.length = 0;
  await m.patrol();
  assert.equal(m.codexLog.length, 1, '终端退出不会让同一分钟重新投递');
  const ent = m.state()[m.WS]['00000001'];
  assert.equal(ent.executor, 'codex');
  assert.equal(ent.pid, null, '退出后落盘清掉已死亡 pid，避免后续轮次重复报退出');
  assert.equal(Number.isSafeInteger(ent.deliveredSlot), true);
  assert.equal(m.patrolLogs.filter((l) => l.startsWith('会话退出 ')).length, 1);

  m.patrolLogs.length = 0;
  await m.patrol();
  assert.equal(m.patrolLogs.filter((l) => l.startsWith('会话退出 ')).length, 0,
    '同一已退出终端不能在后续巡检中反复报告会话退出');
});

test('Codex exit log prioritizes a newer pending slot over the old delivery marker', async (t) => {
  const m = await setupCodexMachine(t, { realDiscover: true });
  const task = makeTask({ cron: '* * * * *', prompt: '退出时仍有待投落点' });
  writeTaskFile(m.WS, [task]);
  const now = Date.now();
  writeJson(m.deps.paths.statePath, { [m.WS]: { '00000001': {
    executor: 'codex', pid: 4242, procStart: 'gone', herdr: 'codex-gone',
    startedAt: Math.floor(now / 1000) - 120, sig: taskSig(task),
    deliveredSlot: now - 120_000, pendingSlot: now - 60_000,
  } } });

  await m.patrol();
  const exitLog = m.patrolLogs.find((line) => line.includes('会话退出'));
  assert.ok(exitLog?.includes('仍有落点尚未完成终端投递'), m.patrolLogs.join('\n'));
  assert.ok(!exitLog.includes('此前已完成终端投递'), exitLog);
});

// ---- 一任务一会话：核心场景 ----

test('two same-time dead-owner tasks get two separate warm sessions and stamps', async (t) => {
  const m = await setupMachine(t);
  const soon = cronAt(300, nowAt(T0)); // 5 分钟后同刻，在 6 分钟提前窗内
  const a = makeTask({ id: '00000002', cron: soon, prompt: '甲日报' });
  const b = makeTask({ id: '00000004', cron: soon, prompt: '乙日报' });
  writeTaskFile(m.WS, [a, b]);

  // 轮 1：各拉各的，两条启动记录、两个 Herdr 根 pid；两条都挂起等待认亲。
  const r1 = await m.patrol();
  assert.equal(m.spawns.length, 2);
  assert.equal(m.spawnLog[0], '00000002');
  assert.equal(m.spawnLog[1], '00000004');
  assert.notEqual(m.spawns[0].rootPid, m.spawns[1].rootPid);
  assert.notEqual(m.spawns[0].herdr, m.spawns[1].herdr);
  assert.deepEqual(r1.map((p) => p.key).sort(),
    ['00000002', '00000004']);
  // 未认亲不盖印。
  assert.equal(sidOf(m, '00000002'), undefined);
  assert.equal(sidOf(m, '00000004'), undefined);

  // 轮 2：两个预热都完成登记 → 各盖各的 sid，不再 spawn 第三个。
  m.claim(m.spawns[0], 'sid-A');
  m.claim(m.spawns[1], 'sid-B');
  await m.patrol();
  assert.equal(m.spawns.length, 2);
  assert.equal(sidOf(m, '00000002'), 'sid-A');
  assert.equal(sidOf(m, '00000004'), 'sid-B');
  assert.equal(fileTasks(m).find((x) => x.id === '00000002').createdByPid,
    m.spawns[0].claudePid);
  assert.equal(fileTasks(m).find((x) => x.id === '00000004').createdByPid,
    m.spawns[1].claudePid);

  // 轮 3：幂等，字节级不动。
  const st = fs.statSync(m.taskfile);
  await m.patrol();
  const st2 = fs.statSync(m.taskfile);
  assert.equal(st2.mtimeNs, st.mtimeNs);
});

test('workspace default model flows into every new task session', async (t) => {
  const m = await setupMachine(t);
  writeJson(path.join(m.WS, '.claude', 'cron-up.json'), {
    model: 'claude-opus-5-5',
  });
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', prompt: '任务甲' }),
    makeTask({ id: '00000004', prompt: '任务乙' }),
  ]);
  await m.patrol();
  assert.equal(m.byTask.get('00000002').model, 'claude-opus-5-5');
  assert.equal(m.byTask.get('00000004').model, 'claude-opus-5-5');
  assert.equal(m.byTask.get('00000002').name, '任务甲');
  assert.equal(m.byTask.get('00000004').name, '任务乙');
  assert.ok(m.patrolLogs.some((line) =>
    line.includes('任务 00000002') && line.includes('模型 claude-opus-5-5')));

  // 改配置不热切换已有会话，也不借巡检重启它们。
  writeJson(path.join(m.WS, '.claude', 'cron-up.json'), { model: 'next-default' });
  await m.patrol();
  assert.equal(m.spawns.length, 2);
  assert.equal(m.byTask.get('00000002').model, 'claude-opus-5-5');
  assert.equal(m.byTask.get('00000004').model, 'claude-opus-5-5');
});

test('invalid workspace model config blocks new spawns but not automatic maintenance', async (t) => {
  const m = await setupMachine(t);
  writeJson(path.join(m.WS, '.claude', 'cron-up.json'), { model: '' });
  writeTaskFile(m.WS, [makeTask({ id: '554e2879', permanent: false })]);
  await m.patrol();
  assert.equal(m.spawns.length, 0);
  assert.equal(m.bucket['00000001'], undefined);
  const maintained = fileTasks(m)[0];
  assert.equal(maintained.id, '00000001');
  assert.equal(maintained.permanent, true);
  assert.ok(m.patrolLogs.some((line) =>
    line.includes('工作区配置无效') && line.includes('不会启动新的会话')));
});

test('cross-round reown refreshes process identity under the same session id', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  await m.patrol(T0);
  const rec = m.spawns[0];
  m.claim(rec, 'sid-warm');
  await m.patrol(T0 + 1);

  // 同一 Herdr 终端下的 claude 进程换了 pid，但 sessionId 保持不变。
  m.alive.delete(rec.claudePid);
  m.claim(rec, 'sid-warm');
  await m.patrol(T0 + 2);

  const stamped = fileTasks(m)[0];
  assert.equal(stamped.createdBySessionId, 'sid-warm');
  assert.equal(stamped.createdByPid, rec.claudePid);
  assert.equal(stamped.createdByProcStart, `cstart-${rec.claudePid}`);
  assert.equal(m.spawns.length, 1);
});

test('large recurring ids are minified before spawning so sessions start with final small ids', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [
    makeTask({ id: '554e2879', prompt: '每日补报' }),
    makeTask({ id: '8c9d6c82', prompt: '每周成本' }),
    makeTask({ id: '2e66e7dc', prompt: '双周周报' }),
  ]);
  await m.patrol();
  assert.deepEqual(m.spawnLog, ['00000001', '00000002', '00000003']);
  assert.deepEqual(fileTasks(m).map((task) => task.id),
    ['00000001', '00000002', '00000003']);
  assert.deepEqual(Object.keys(m.state()[m.WS]).sort(),
    ['00000001', '00000002', '00000003']);
  for (const [from, to, summary] of [
    ['554e2879', '00000001', '每日补报'],
    ['8c9d6c82', '00000002', '每周成本'],
    ['2e66e7dc', '00000003', '双周周报'],
  ]) {
    assert.ok(m.patrolLogs.some((line) => line.includes('任务改号')
      && line.includes(`${from} → ${to}`) && line.includes(summary)));
  }
  const first = fs.statSync(m.taskfile, { bigint: true });
  await m.patrol();
  const second = fs.statSync(m.taskfile, { bigint: true });
  assert.equal(m.spawns.length, 3, '改号后复用原会话，不重复启动');
  assert.equal(second.ino, first.ino, '第二轮维护字节级不动');
  assert.equal(second.mtimeNs, first.mtimeNs);
});

test('id allocation avoids live state left by a deleted task without killing it', async (t) => {
  const m = await setupMachine(t);
  const stalePid = 4242;
  m.alive.add(stalePid);
  m.bucket['00000001'] = {
    ws: m.WS,
    taskId: '00000001',
    sig: 'deleted-task',
    pid: stalePid,
    procStart: `start-${stalePid}`,
    startedAt: T0,
    fails: 0,
  };
  writeTaskFile(m.WS, [makeTask({ id: '554e2879' })]);

  await m.patrol();

  assert.equal(fileTasks(m)[0].id, '00000002');
  assert.equal(m.bucket['00000002'].pid, m.spawns[0].rootPid);
  assert.equal(m.bucket['00000001'], undefined);
  assert.equal(m.alive.has(stalePid), true, '旧任务会话不自动关闭，也绝不接给新任务');
});

test('id allocation avoids still-live Herdr terminal of a previously deleted task', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask({ id: '00000001', prompt: '旧周期任务' })]);
  await m.patrol();
  const oldRec = m.spawns[0];

  // 第 2 轮：旧任务被删，终端保持存活并从 state 脱管。
  writeTaskFile(m.WS, []);
  await m.patrol(T0 + 1);
  assert.equal(m.alive.has(oldRec.rootPid), true);
  assert.deepEqual(m.bucket, {});

  // 第 3 轮：新周期任务需要改小号时，查询 Herdr 排除已脱管但仍存活的 00000001。
  let listed = 0;
  m.deps.listHerdrTerminals = () => {
    listed += 1;
    return [{
      address: oldRec.herdr,
      cwd: m.WS,
      pid: oldRec.rootPid,
      kind: 'task',
      taskId: '00000001',
      state: 'live',
      title: '旧周期任务',
    }];
  };
  writeTaskFile(m.WS, [makeTask({ id: '554e2879', prompt: '新周期任务' })]);
  await m.patrol(T0 + 2);

  assert.equal(listed, 1);
  assert.equal(fileTasks(m)[0].id, '00000002');
  assert.equal(m.spawns.length, 2);
  assert.equal(m.bucket['00000002'].pid, m.spawns[1].rootPid);
  assert.equal(m.alive.has(oldRec.rootPid), true);

  // 第 4 轮：没有任务需要改小号，不再查询 Herdr 终端列表。
  await m.patrol(T0 + 3);
  assert.equal(listed, 1, '无需改号时不查询 Herdr 终端列表');
});

test('Herdr query failure before minify skips id rewrite without dropping pending warmups', async (t) => {
  const m = await setupMachine(t);
  m.deps.listHerdrTerminals = () => { throw new Error('hc ls timed out'); };
  writeTaskFile(m.WS, [makeTask({ id: '554e2879', prompt: '待改号任务', permanent: false })]);

  const pending = await m.patrol();

  assert.equal(fileTasks(m)[0].id, '554e2879', '查不到 Herdr 终端时跳过改号，避免撞号');
  assert.equal(fileTasks(m)[0].permanent, true, '续期仍照常执行');
  assert.equal(pending.length, 1, '本轮新拉起的会话仍进入等待登记');
  assert.ok(m.patrolLogs.some((l) => l.includes('改号前检查 Herdr 终端失败')));
});

test('delayed minify after a skipped round migrates non-live state to the new small id', async (t) => {
  const m = await setupCodexMachine(t);
  const slot = nowAt(T0).getTime();
  m.bucket['554e2879'] = {
    ws: m.WS,
    taskId: '554e2879',
    executor: 'codex',
    pid: null,
    startedAt: T0 - 30,
    deliveredSlot: slot,
    fails: 0,
  };
  writeTaskFile(m.WS, [makeTask({ id: '554e2879', cron: cronAt(0, nowAt(T0)) })]);

  await m.patrol();

  assert.equal(fileTasks(m)[0].id, '00000001');
  assert.equal(m.bucket['554e2879'], undefined);
  assert.equal(m.bucket['00000001']?.deliveredSlot, slot);
  assert.equal(m.codexLog.length, 0, '搬移已投标记后不重复投递同一落点');
});

test('a large recurring task added after initial read is not minified without checking Herdr', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask({ id: '00000002', prompt: '已有小号', permanent: false })]);
  let listed = 0;
  m.deps.listHerdrTerminals = () => {
    listed += 1;
    return [{
      address: 't-detached',
      cwd: m.WS,
      pid: 9999,
      kind: 'task',
      taskId: '00000001',
      state: 'live',
      title: '已脱管旧终端',
    }];
  };
  m.alive.add(9999);

  const originalLoad = m.deps.loadTaskDoc;
  let loads = 0;
  m.deps.loadTaskDoc = (file) => {
    loads += 1;
    if (file === m.taskfile && loads === 2) {
      writeTaskFile(m.WS, [
        makeTask({ id: '00000002', prompt: '已有小号', permanent: false }),
        makeTask({ id: '554e2879', prompt: '并发新增大号', permanent: false }),
      ]);
    }
    return originalLoad(file);
  };

  await m.patrol();
  assert.equal(listed, 0, '初读无需改号时不查 Herdr');
  assert.ok(fileTasks(m).some((task) => task.id === '554e2879'),
    '未查 Herdr 排除名单时不得趁 maintain 顺手改号');

  await m.patrol(T0 + 1);
  assert.equal(listed, 1, '下轮看见大号任务后先查 Herdr 再改号');
  assert.ok(fileTasks(m).some((task) => task.id === '00000003'),
    '排除存活旧终端 00000001 与已有 00000002，分配 00000003');
});

test('concurrent task-file change during initial maintenance defers spawning until clean rewrite', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const original = makeTask({ id: '554e2879' });
  writeTaskFile(m.WS, [original]);
  m.claimAt(() => m.spawns[0], 1);
  const loadTaskDoc = m.deps.loadTaskDoc;
  let reads = 0;
  m.deps.loadTaskDoc = (file) => {
    const doc = loadTaskDoc(file);
    reads += 1;
    if (file === m.taskfile && reads === 2) {
      // 第一步维护读到任务后发生并发写入：本轮暂缓维护与新启动，避免以旧大号启动。
      writeJson(file, doc);
    }
    return doc;
  };

  await m.patrol();
  assert.equal(fileTasks(m)[0].id, original.id);
  assert.equal(m.spawns.length, 0);

  await m.patrol();
  assert.equal(fileTasks(m)[0].id, '00000001');
  assert.equal(m.state()[m.WS]['00000001'].pid, m.spawns[0].rootPid);
  assert.equal(m.spawns.length, 1);
});

test('a __proto__ task id is normalized without prototype pollution or duplicate spawns', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ id: '__proto__' })]);
  await m.patrol();
  const first = m.state();
  assert.ok(Object.hasOwn(first[m.WS], '00000001'));
  assert.ok(!Object.hasOwn(first[m.WS], '__proto__'));
  assert.equal(first[m.WS]['00000001'].pid, m.spawns[0].rootPid);
  await m.patrol();
  assert.equal(m.spawns.length, 1, '改号落盘再读取后仍应复用同一代预热');
  assert.ok(Object.hasOwn(m.state()[m.WS], '00000001'));
});

test('cooldown for one task never blocks the other task', async (t) => {
  const m = await setupMachine(t);
  // 甲永远拉不起来；乙正常。
  m.hooks.set('00000002', { failSpawn: true });
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', prompt: '甲' }),
    makeTask({ id: '00000004', prompt: '乙' }),
  ]);
  for (let i = 0; i < FAIL_LIMIT; i++) {
    await m.patrol(T0 + i);
    // 乙首轮就成功，之后不再 spawn。
    assert.equal(m.spawns.filter((r) => r.taskId === '00000004').length, 1);
  }
  const a = m.bucket['00000002'];
  const b = m.bucket['00000004'];
  assert.equal(a.fails, FAIL_LIMIT);
  assert.ok(a.cooldownUntil > T0);
  assert.equal(b.fails, 0);
  assert.ok(m.alive.has(b.pid));

  // 冷却期间甲不再尝试，乙照常活着。
  await m.patrol(T0 + 10);
  assert.equal(m.spawns.filter((r) => r.taskId === '00000002').length, 0);

  // 冷却结束：甲缓刑重试，计数清零（冷却时间戳盖在第三轮 T0+2）。
  m.hooks.delete('00000002');
  await m.patrol(T0 + COOLDOWN_SECONDS + 10);
  const a2 = m.bucket['00000002'];
  assert.equal(a2.fails, 0);
  assert.ok(m.alive.has(a2.pid));
});

test('a live creator session is fully respected: no spawn, no stamp', async (t) => {
  const m = await setupMachine(t);
  const creatorSid = 'creator-lives';
  m.addUser(creatorSid);
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', prompt: '甲', createdBySessionId: creatorSid }),
    makeTask({ id: '00000004', prompt: '乙' }), // 死主，照常预热
  ]);
  await m.patrol();
  await m.patrol(T0 + 1);
  assert.deepEqual(m.spawns.map((r) => r.taskId), ['00000004']);
  // 活创建者的任务归属一字未动。
  assert.equal(sidOf(m, '00000002'), creatorSid);
  assert.equal(fileTasks(m).find((x) => x.id === '00000002').createdByPid,
    undefined);
  assert.ok(m.patrolLogs.some((line) => line.includes('不预热')
    && line.includes('00000002') && line.includes('creator-lives')));
});

test('identical content with one live creator stamps only the dead-owner id', async (t) => {
  const m = await setupMachine(t);
  const creatorSid = 'creator-lives';
  m.addUser(creatorSid);
  const soon = cronAt(300, nowAt(T0));
  const base = { cron: soon, prompt: '完全一样', createdAt: T0 * 1000 - 1000 };
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', ...base, createdBySessionId: creatorSid }),
    makeTask({ id: '00000004', ...base, createdBySessionId: 'creator-dead' }),
  ]);
  await m.patrol();
  assert.deepEqual(m.spawns.map((r) => r.taskId), ['00000004']);
  m.claim(m.spawns[0], 'sid-dead-task');
  await m.patrol(T0 + 1);
  assert.equal(sidOf(m, '00000002'), creatorSid);
  assert.equal(fileTasks(m).find((x) => x.id === '00000002').createdByPid,
    undefined);
  assert.equal(sidOf(m, '00000004'), 'sid-dead-task');
  assert.equal(m.spawns.length, 1);
});

test('identical-content tasks with different ids stamp their own warm sessions', async (t) => {
  const m = await setupMachine(t);
  const soon = cronAt(300, nowAt(T0));
  // 同毫秒、同 prompt、同 cron，只有 id 不同：内容签名相同也不再串盖。
  const base = { cron: soon, prompt: '完全一样', createdAt: T0 * 1000 - 1000 };
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', ...base }),
    makeTask({ id: '00000004', ...base }),
  ]);
  await m.patrol();
  assert.equal(m.spawns.length, 2);
  m.claim(m.spawns[0], 'sid-A');
  m.claim(m.spawns[1], 'sid-B');
  await m.patrol(T0 + 1);
  assert.equal(sidOf(m, '00000002'), 'sid-A');
  assert.equal(sidOf(m, '00000004'), 'sid-B');
  assert.ok(m.alive.has(m.spawns[0].rootPid));
  assert.ok(m.alive.has(m.spawns[1].rootPid));
});

// ---- 卡死 ----

test('warmup alive but unregistered past grace is retired and respawned', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  await m.patrol(T0);
  const first = m.spawns[0];
  // 宽限内：不动。
  await m.patrol(T0 + WARMUP_GRACE_SECONDS);
  assert.equal(m.spawns.length, 1);
  // 超宽限仍未认亲：杀掉并同轮重拉。
  await m.patrol(T0 + WARMUP_GRACE_SECONDS + 1);
  assert.equal(m.spawns.length, 2);
  assert.ok(!m.alive.has(first.rootPid));
  assert.equal(m.bucket['00000001'].fails, 1);
  assert.equal(m.bucket['00000001'].pid, m.spawns[1].rootPid);
});

test('stuck warmup with a live creator is killed but not respawned', async (t) => {
  const m = await setupMachine(t);
  const creatorSid = 'creator-lives';
  m.addUser(creatorSid);
  writeTaskFile(m.WS, [
    makeTask({ createdBySessionId: creatorSid }),
  ]);
  // 制造一个已在跟踪却没认亲的条目（外部预热垃圾）。
  const stuckPid = 900;
  m.alive.add(stuckPid);
  m.bucket['00000001'] = {
    ws: m.WS, taskId: '00000001', pid: stuckPid,
    procStart: `start-${stuckPid}`, startedAt: T0 - WARMUP_GRACE_SECONDS - 1,
    fails: 0,
  };
  await m.patrol(T0);
  assert.ok(!m.alive.has(stuckPid));
  assert.equal(m.spawns.length, 0, '活创建者可承接，不另拉');
  assert.equal(m.bucket['00000001'], undefined);
});

// ---- resume 接管 ----

test('resume in terminal is respected via creatorSessionAlive; closes → fails reset and respawn', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  await m.patrol(T0);
  const rec = m.spawns[0];
  m.claim(rec, 'sid-warm');
  await m.patrol(T0 + 1); // 盖印
  assert.equal(sidOf(m, '00000001'), 'sid-warm');

  // 用户在终端 --resume：Herdr 根进程死、裸 claude 持同 sid 活。
  const bare = m.resume(rec);
  await m.patrol(T0 + 2);
  assert.equal(m.spawns.length, 1, '不双开');
  assert.ok(m.alive.has(bare), '用户的裸 claude 不被杀');
  assert.equal(m.bucket['00000001'], undefined, '旧死条目直接清除');

  // 多轮稳定。
  await m.patrol(T0 + 3);
  assert.equal(m.spawns.length, 1);

  // 用户关闭接管会话：从 0 失败重拉。
  m.closeResume('sid-warm');
  await m.patrol(T0 + 4);
  assert.equal(m.spawns.length, 2);
  assert.equal(m.bucket['00000001'].fails, 0);
});

// ---- 下一代预热时替换上一代（按单任务）----

function recycleTask(over = {}) {
  // 上一代 15 分钟前已投递，下一落点在 15 分钟后；因此下一代预热起点
  // 是 9 分钟后。日期字段虽具体，recurring=true 仍按周期任务处理。
  return makeTask({
    id: '00000001',
    cron: cronAt(900, nowAt(T0)),
    lastFiredAt: (T0 - 900) * 1000,
    ...over,
  });
}
const NEXT_WARMUP = T0 + 540;

// 手工布置一条「已认亲、本代执行过」的预热（窗口外任务在启动轮走不了
// 真实 spawn 流程，回收用例直接构造终态）。
function seedWarm(m, task, { startedAt = T0 - 1000, claimed = true,
  sid = 'sid-warm' } = {}) {
  writeTaskFile(m.WS, [task]);
  const rootPid = 500;
  const claudePid = claimed ? 502 : null;
  m.alive.add(rootPid);
  if (claudePid !== null) m.alive.add(claudePid);
  const rec = {
    ws: m.WS, taskId: '00000001', rootPid, herdr: 't500',
    claimed, sid: claimed ? sid : null, claudePid,
  };
  m.spawns.push(rec);
  m.byTask.set('00000001', rec);
  const ent = {
    ws: m.WS,
    taskId: '00000001',
    pid: rootPid,
    procStart: `start-${rootPid}`,
    startedAt,
    fails: 0,
    herdr: rec.herdr,
  };
  if (claimed) {
    ent.sessionId = sid;
    ent.claudePid = claudePid;
    ent.claudeProcStart = `cstart-${claudePid}`;
  }
  m.bucket['00000001'] = ent;
  return rec;
}

test('a fired generation is retained until the next warmup window', async (t) => {
  const m = await setupMachine(t);
  const rec = seedWarm(m, recycleTask());
  await m.patrol(T0);
  assert.ok(m.alive.has(rec.rootPid));
  assert.equal(m.spawns.length, 1, '未到下一代预热窗口前不提前换代');
});

test('next warmup stops the old generation and starts its replacement on the first hit when not working', async (t) => {
  const m = await setupMachine(t);
  const rec = seedWarm(m, recycleTask());
  const pending = await m.patrol(NEXT_WARMUP);
  assert.ok(!m.alive.has(rec.rootPid));
  assert.equal(m.spawns.length, 2);
  const replacement = m.spawns[1];
  assert.ok(m.alive.has(replacement.rootPid));
  assert.equal(m.bucket['00000001'].pid, replacement.rootPid);
  assert.deepEqual(pending.map((p) => p.pid), [replacement.rootPid]);
  assert.ok(m.patrolLogs.some((line) => line.includes('已进入下一次预热窗口')));
});

for (const [name, over, isBusy] of [
  ['the previous generation never fired',
    { lastFiredAt: (T0 - 5000) * 1000 }, false],
  ['the Herdr terminal is still working', {}, true],
  ['there is no separate warmup gap',
    { cron: '*/5 * * * *' }, false],
]) {
  test(`no replacement when ${name}`, async (t) => {
    const m = await setupMachine(t);
    const rec = seedWarm(m, recycleTask(over));
    m.setBusy('00000001', isBusy);
    await m.patrol(NEXT_WARMUP);
    assert.ok(m.alive.has(rec.rootPid));
    assert.equal(m.spawns.length, 1);
  });
}

test('unregistered spawning session is never recycled by the generation path', async (t) => {
  const m = await setupMachine(t);
  const rec = seedWarm(m, recycleTask(), { claimed: false });
  await m.patrol(T0);
  assert.ok(m.alive.has(rec.rootPid));
});

test('invalid workspace config preserves live sessions instead of killing before freezing spawns', async (t) => {
  // Claude 侧：进入下一次预热窗口时配置损坏，不关上一代活会话。
  const claude = await setupMachine(t);
  const rec = seedWarm(claude, recycleTask());
  fs.writeFileSync(path.join(claude.WS, '.claude', 'cron-up.json'), '{ broken');
  await claude.patrol(NEXT_WARMUP);
  assert.equal(claude.alive.has(rec.rootPid), true, '配置损坏时不杀仍在场兜底的 Claude 会话');
  assert.equal(claude.spawns.length, 1);

  // Codex 侧：配置损坏时不得误判成切回 Claude 而杀掉 Codex 终端或清掉已投标记。
  const codex = await setupCodexMachine(t);
  const oneShot = makeTask({
    id: '7695bcab',
    recurring: false,
    permanent: false,
    cron: cronAt(0, nowAt(T0)),
    createdAt: (T0 - 600) * 1000,
    prompt: '一次性 Codex 任务',
  });
  writeTaskFile(codex.WS, [oneShot]);
  await codex.patrol();
  const codexRec = codex.spawns[0];
  assert.equal(codex.codexLog.length, 1);
  fs.writeFileSync(path.join(codex.WS, '.claude', 'cron-up.json'), '{ broken');
  await codex.patrol(T0 + 1);
  assert.equal(codex.alive.has(codexRec.rootPid), true, '配置损坏时不误杀 Codex 终端');
  assert.equal(codex.bucket['7695bcab']?.executor, 'codex');
  assert.equal(Number.isSafeInteger(codex.bucket['7695bcab']?.deliveredSlot), true);
  // 修复配置后，原有 deliveredSlot 仍在，不会重复投递。
  codex.useCodex();
  await codex.patrol(T0 + 2);
  assert.equal(codex.codexLog.length, 1);
});

test('generation replacement integrates raw Herdr get JSON status end-to-end', async (t) => {
  const m = await setupMachine(t);
  const rec = seedWarm(m, recycleTask());
  m.deps.sessionCanRecycle = sessionCanRecycle;
  m.deps.findHerdr = () => '/opt/herdr/hc';
  let statusState = 'working';
  m.deps.execFile = (file, args) => {
    assert.deepEqual(args, ['get', '--json', rec.herdr]);
    return {
      status: 0,
      stdout: JSON.stringify({
        address: rec.herdr,
        pid: rec.rootPid,
        state: 'live',
        status: { app: 'claude-code', state: statusState },
      }),
      stderr: '',
    };
  };

  await m.patrol(NEXT_WARMUP);
  assert.equal(m.alive.has(rec.rootPid), true, 'Herdr 报告 working 时不打断');
  assert.equal(m.spawns.length, 1);

  statusState = 'done';
  await m.patrol(NEXT_WARMUP + 1);
  assert.equal(m.alive.has(rec.rootPid), false, 'Herdr 报告 done 时当轮关闭旧代');
  assert.equal(m.spawns.length, 2, '同一轮启动新一代会话');
});

// ---- 任务消失 / 清空 / 损坏 ----

test('deleting one task or emptying the file stops tracking without killing live sessions', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', prompt: '甲' }),
    makeTask({ id: '00000004', prompt: '乙' }),
  ]);
  await m.patrol();
  m.claim(m.spawns.find((r) => r.taskId === '00000002'), 'sid-A');
  m.claim(m.spawns.find((r) => r.taskId === '00000004'), 'sid-B');
  await m.patrol(T0 + 1);

  // 删甲，留乙：甲从 state 移出，但不杀存活终端。
  writeTaskFile(m.WS, [makeTask({ id: '00000004', prompt: '乙' })]);
  await m.patrol(T0 + 2);
  assert.ok(m.alive.has(m.byTask.get('00000002').rootPid));
  assert.ok(m.alive.has(m.byTask.get('00000004').rootPid));
  assert.equal(m.bucket['00000002'], undefined);
  assert.ok(m.bucket['00000004']);

  // 清空：乙也从 state 移出，同样保留存活终端。
  writeTaskFile(m.WS, []);
  await m.patrol(T0 + 3);
  assert.ok(m.alive.has(m.byTask.get('00000004').rootPid));
  assert.deepEqual(m.bucket, {});
  assert.ok(m.patrolLogs.some((l) => l.includes('停止跟踪') && l.includes('任务列表已清空')));
  assert.ok(!m.patrolLogs.some((l) => l.includes('回收')));
});

test('one-shot task disappearing after firing never kills its running session', async (t) => {
  const m = await setupMachine(t);
  const oneShot = makeTask({
    id: '7695bcab',
    recurring: false,
    permanent: false,
    cron: cronAt(120, nowAt(T0)),
    createdAt: (T0 - 600) * 1000,
    prompt: '一次性任务',
  });
  const recurring = makeTask({ id: '00000001', prompt: '常驻周期任务' });
  writeTaskFile(m.WS, [oneShot, recurring]);
  await m.patrol();
  const oneShotRec = m.spawns.find((r) => r.taskId === '7695bcab');
  m.claim(oneShotRec, 'sid-oneshot');
  await m.patrol(T0 + 1);

  // 上游触发一次性任务时立即把它从 scheduled_tasks.json 移除。
  writeTaskFile(m.WS, [recurring]);
  await m.patrol(T0 + 2);

  assert.equal(m.alive.has(oneShotRec.rootPid), true, '一次性任务执行中绝不能被巡检关闭');
  assert.equal(m.bucket['7695bcab'], undefined, '已从 state 停止跟踪');
  assert.ok(m.patrolLogs.some((l) => l.includes('停止跟踪') && l.includes('7695bcab')));
  assert.ok(!m.patrolLogs.some((l) => l.includes('回收') && l.includes('7695bcab')));
});

test('unreadable task file freezes every entry', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  await m.patrol();
  const pid = m.spawns[0].rootPid;
  fs.writeFileSync(m.taskfile, '{ broken');
  await m.patrol(T0 + 1);
  assert.ok(m.alive.has(pid));
  assert.ok(m.bucket['00000001']);
});

// ---- 孤儿认领 ----

test('orphan Herdr terminal is adopted by its task identity without respawning', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  const orphanPid = 777;
  m.alive.add(orphanPid);
  m.deps.findHerdrOrphan = (ws, taskId) => {
    assert.equal(ws, m.WS);
    assert.equal(taskId, '00000001');
    return { pid: orphanPid, procStart: 'start', herdr: 't7' };
  };
  const pending = await m.patrol();
  assert.equal(m.spawns.length, 0, '认回 Herdr 孤儿，不新拉');
  assert.equal(m.bucket['00000001'].pid, orphanPid);
  assert.equal(m.bucket['00000001'].herdr, 't7');
  assert.deepEqual(pending.map((p) => p.pid), [orphanPid]);
});

test('failed-start entry still adopts its live Herdr terminal before respawning', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  m.bucket['00000001'] = {
    ws: m.WS, taskId: '00000001', pid: null, startedAt: T0, fails: 1,
  };
  m.alive.add(777);
  m.deps.findHerdrOrphan = () => ({ pid: 777, procStart: 'start-777', herdr: 't7' });
  await m.patrol();
  assert.equal(m.spawns.length, 0, 'pid=null 不代表 Herdr 中没有存活终端');
  assert.equal(m.bucket['00000001'].pid, 777);
  assert.equal(m.bucket['00000001'].fails, 0);
});

test('orphan query failure blocks a replacement spawn', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask()]);
  m.deps.findHerdrOrphan = () => { throw new Error('hc ls timed out'); };
  await assert.rejects(m.patrol(), /hc ls timed out/);
  assert.equal(m.spawns.length, 0);
});

// ---- 无有效任务 id ----

test('tasks without ids are skipped without maintenance or anonymous state', async (t) => {
  const m = await setupMachine(t);
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  const a = makeTask({ prompt: '无 id 任务', permanent: false });
  delete a.id;
  writeTaskFile(m.WS, [a, { ...a }]);
  const before = fs.readFileSync(m.taskfile, 'utf-8');
  await m.patrol();
  assert.equal(m.spawns.length, 0);
  assert.deepEqual(m.bucket, {});
  assert.equal(fs.readFileSync(m.taskfile, 'utf-8'), before);
  assert.ok(lines.some((l) => l.includes('任务缺少有效 id') && l.includes('2 条')));
});

// ---- 一次性错过补执行窗口 ----

test('missed one-shot task is treated as wanted', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [
    makeTask({
      id: '00000009',
      recurring: false,
      cron: cronAt(300, nowAt(T0 - 900)), // 落点 = 创建后 5 分钟 = 现在前 5 分钟
      createdAt: (T0 - 900) * 1000,
    }),
  ]);
  await m.patrol(T0);
  assert.deepEqual(m.spawns.map((r) => r.taskId), ['00000009']);
});

// ---- cmdRun 集成 ----

test('cmdRun end-to-end: two tasks, two sessions, nested state persisted', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', prompt: '甲' }),
    makeTask({ id: '00000004', prompt: '乙' }),
  ]);
  assert.equal(await m.patrol(), true);
  const st = m.state();
  assert.ok(st[m.WS]['00000002']);
  assert.ok(st[m.WS]['00000004']);
  assert.notEqual(st[m.WS]['00000002'].pid, st[m.WS]['00000004'].pid);
  assert.deepEqual(Object.keys(readJson(m.deps.paths.heartbeatPath)), ['ranAt']);
});

test('cmdRun: passive death between rounds is reported with task id', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  writeTaskFile(m.WS, [makeTask()]);
  await m.patrol();
  const pid = m.spawns[0].rootPid;
  m.kill(m.spawns[0]);
  lines.length = 0;
  await m.patrol();
  assert.ok(lines.some((l) => l.includes('会话退出') && l.includes('00000001')
    && l.includes(`pid=${pid}`) && l.includes('尚未完成登记')));
});

test('cmdRun: a claimed session exit is neutral rather than a startup failure', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  writeTaskFile(m.WS, [makeTask()]);
  await m.patrol();
  m.claim(m.spawns[0], 'sid-normal-exit');
  await m.patrol();
  m.kill(m.spawns[0]);
  lines.length = 0;
  await m.patrol();
  const line = lines.find((l) => l.includes('会话退出') && l.includes('00000001'));
  assert.ok(line.includes('此前已完成登记'));
  assert.ok(line.includes('不代表任务成功或失败'));
  assert.ok(!line.includes('排查启动过程'));
});

test('cmdRun: mid-round death of a claimed session is reported, while mid-round resume stays quiet', async (t) => {
  // 场景一：已登记会话在平静轮（无新 spawn）轮中真实死亡，必须补报退出，不能被轮初 details 吞掉。
  const died = await setupMachine(t, { realDiscover: true });
  const diedLines = [];
  died.deps.log = (msg) => diedLines.push(msg);
  writeTaskFile(died.WS, [makeTask({ cron: '30 3 1 1 *' })]);
  await died.patrol();
  // 先用窗口内任务拉起并认亲，再改回远期任务构造平静轮。
  writeTaskFile(died.WS, [makeTask()]);
  await died.patrol();
  const rec = died.spawns[0];
  died.claim(rec, 'sid-mid-die');
  await died.patrol();
  writeTaskFile(died.WS, [makeTask({ cron: '30 3 1 1 *' })]);
  const origRead = died.deps.readTasks;
  died.deps.readTasks = (ws) => {
    died.kill(rec);
    return origRead(ws);
  };
  diedLines.length = 0;
  await died.patrol();
  assert.ok(diedLines.some((l) => l.includes('会话退出') && l.includes('00000001')),
    diedLines.join('\n'));

  // 场景二：轮中被用户 --resume 接管，重扫仍能看见同一 sessionId，不误报退出。
  const resumed = await setupMachine(t, { realDiscover: true });
  const resumedLines = [];
  resumed.deps.log = (msg) => resumedLines.push(msg);
  writeTaskFile(resumed.WS, [makeTask()]);
  await resumed.patrol();
  const rec2 = resumed.spawns[0];
  resumed.claim(rec2, 'sid-mid-resume');
  await resumed.patrol();
  writeTaskFile(resumed.WS, [makeTask({ cron: '30 3 1 1 *' })]);
  const origRead2 = resumed.deps.readTasks;
  resumed.deps.readTasks = (ws) => {
    resumed.resume(rec2);
    return origRead2(ws);
  };
  resumedLines.length = 0;
  await resumed.patrol();
  assert.ok(!resumedLines.some((l) => l.includes('会话退出')), resumedLines.join('\n'));
});

test('cmdRun: persistent-window skip diagnostics do not repeat every round', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const creatorSid = 'creator-lives';
  m.addUser(creatorSid);
  writeTaskFile(m.WS, [makeTask({
    id: '00000002', createdBySessionId: creatorSid,
  })]);
  await m.patrol();
  await m.patrol();
  const lines = m.patrolLogs.filter((line) => line.includes('不预热')
    && line.includes('00000002'));
  assert.equal(lines.length, 1);
});

// ---- cmdRun 轮内等待认亲盖印 ----

test('task file disappearing before initial maintenance skips spawning cleanly', async (t) => {
  const m = await setupMachine(t);
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  const originalLoad = m.deps.loadTaskDoc;
  let loads = 0;
  m.deps.loadTaskDoc = (file) => {
    loads += 1;
    return loads === 2 ? null : originalLoad(file);
  };
  const pending = await m.patrol();
  assert.deepEqual(pending, []);
  assert.equal(m.spawns.length, 0);
});

test('cmdRun: registration during in-round wait is claimed and stamped same round', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ id: '00000002', prompt: '甲日报' })]);
  m.claimAt(() => m.byTask.get('00000002'), 1, 'sid-A');
  assert.equal(await m.patrol(), true);
  // 第 1 拍认到即收尾：一次 sleep；扫描 = 轮初 + 进入先扫 + 拍内重扫。
  assert.equal(m.polls(), 1);
  assert.equal(m.scans(), 3);
  assert.equal(sidOf(m, '00000002'), 'sid-A');
  assert.equal(fileTasks(m).find((x) => x.id === '00000002').createdByPid,
    m.byTask.get('00000002').claudePid);
  const ent = m.state()[m.WS]['00000002'];
  assert.equal(ent.sessionId, 'sid-A');
  assert.equal(ent.fails, 0);
  assert.ok(m.patrolLogs.some((line) => line.includes('已登记')
    && line.includes('00000002') && line.includes('sid-A')));
  assert.ok(m.patrolLogs.some((line) => line.includes('已过户')
    && line.includes('00000002') && line.includes('sid-A')));
});

test('cmdRun: unregistered warm session is waited out but not killed or counted', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  assert.equal(await m.patrol(), true);
  // 8 拍打满：扫描 = 轮初 + 进入先扫 + 8 次重扫；进程活着、零失败、未盖印。
  assert.equal(m.polls(), 8);
  assert.equal(m.scans(), 10);
  const rec = m.byTask.get('00000002');
  assert.ok(m.alive.has(rec.rootPid));
  assert.equal(m.spawns.length, 1);
  assert.equal(sidOf(m, '00000002'), undefined);
  const ent = m.state()[m.WS]['00000002'];
  assert.equal(ent.pid, rec.rootPid);
  assert.equal(ent.fails, 0);
  assert.equal(ent.sessionId, undefined);
  assert.ok(m.patrolLogs.some((line) => line.includes('等待登记')
    && line.includes('00000002') && line.includes('后续巡检继续检查')));
});

test('cmdRun: pending session dying during wait counts a failure and is kept', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  m.killAt(() => m.byTask.get('00000002'), 2);
  assert.equal(await m.patrol(), true);
  // 第 2 拍死亡被认出后集合清空，不再睡满 8 拍；当轮不重拉。
  assert.equal(m.polls(), 2);
  assert.equal(m.spawns.length, 1);
  // 真拉起过却死掉要计一次失败：条目 pid 置空、fails=1、在冷却窗口内保留，
  // 下轮重拉。若丢弃，启动即崩的环境会每轮全新计数、永不冷却。
  const ent = m.state()[m.WS]['00000002'];
  assert.equal(ent.pid, null);
  assert.equal(ent.fails, 1);
  // 启动后二十几秒内自然死亡仍报「会话退出」，不静默。
  assert.ok(lines.some((l) => l.includes('会话退出') && l.includes('00000002')));
});

test('cmdRun: warm sessions dying in the wait window reach cooldown in three rounds', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  // 连续三轮：每轮拉起的会话都在等待期第 1 拍死亡。
  for (let round = 1; round <= 3; round += 1) {
    m.killAt(() => m.spawns[m.spawns.length - 1], 1);
    await m.patrol();
  }
  const ent = m.state()[m.WS]['00000002'];
  assert.equal(ent.fails, FAIL_LIMIT);
  assert.ok(ent.cooldownUntil > Math.floor(Date.now() / 1000));
  assert.ok(lines.some((l) => l.includes('冷却') && l.includes('00000002')));
  // 冷却期内不再拉起新会话。
  const spawnsBefore = m.spawns.length;
  await m.patrol();
  assert.equal(m.spawns.length, spawnsBefore);
});

test('cmdRun: two tasks claimed on different polls are both stamped same round', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', prompt: '甲' }),
    makeTask({ id: '00000004', prompt: '乙' }),
  ]);
  m.claimAt(() => m.byTask.get('00000002'), 1, 'sid-A');
  m.claimAt(() => m.byTask.get('00000004'), 3, 'sid-B');
  assert.equal(await m.patrol(), true);
  assert.equal(m.polls(), 3);
  assert.equal(sidOf(m, '00000002'), 'sid-A');
  assert.equal(sidOf(m, '00000004'), 'sid-B');
  const summary = m.patrolLogs.find((line) => line.includes('巡检结束：'));
  assert.ok(summary.includes('活动 Claude 会话 2 个'), summary);
  assert.ok(summary.includes('启动 2、过户 2'), summary);
});

test('cmdRun: partial claim of identical-content tasks stamps only the claimed id', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const base = { cron: cronAt(300), prompt: '完全一样', createdAt: Date.now() - 1000 };
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002', ...base }),
    makeTask({ id: '00000004', ...base }),
  ]);
  m.claimAt(() => m.byTask.get('00000002'), 1, 'sid-A');
  assert.equal(await m.patrol(), true);
  assert.equal(sidOf(m, '00000002'), 'sid-A');
  assert.equal(sidOf(m, '00000004'), undefined,
    '未认亲的另一条不能按内容签名跟着盖印');
  assert.equal(m.polls(), 8, '另一条仍等待到本轮预算结束');
  const st = m.state()[m.WS];
  assert.equal(st['00000002'].sessionId, 'sid-A');
  assert.equal(st['00000004'].sessionId, undefined);
});

test('cmdRun prepares the naming anchor once for new sessions and failure does not block them', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [
    makeTask({ id: '00000002' }),
    makeTask({ id: '00000004' }),
  ]);
  let calls = 0;
  m.deps.ensureHerdrAnchor = (hc) => {
    assert.equal(hc, '/mock/hc');
    calls += 1;
    throw new Error('hc unavailable');
  };
  assert.equal(await m.patrol(), true);
  assert.equal(calls, 1);
  assert.equal(m.spawns.length, 2);
  assert.ok(m.patrolLogs.some((line) => line.includes('hc unavailable')
    && line.includes('后续需要新会话时重试锚点')));
});

test('cmdRun leaves the anchor alone until a Claude session is actually launched', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, []);
  let calls = 0;
  m.deps.ensureHerdrAnchor = () => {
    calls += 1;
    return { pid: 4242, procStart: 'start', herdr: 'ta', titleError: 'send failed' };
  };
  assert.equal(await m.patrol(), true);
  assert.equal(await m.patrol(), true);
  assert.equal(calls, 0, '平静巡检不查询、不补建锚点');

  const creatorPid = m.addUser('creator-online');
  writeTaskFile(m.WS, [makeTask({
    id: '00000002', createdBySessionId: 'creator-online',
  })]);
  assert.equal(await m.patrol(), true);
  assert.equal(calls, 0, '原创建者在线时不需要新会话，也不准备锚点');
  assert.equal(m.spawns.length, 0);

  m.alive.delete(creatorPid);
  assert.equal(await m.patrol(), true);
  assert.equal(calls, 1, '首个真正的新 Claude 会话启动前才准备锚点');
  assert.equal(m.spawns.length, 1);
  assert.equal(await m.patrol(), true);
  assert.equal(calls, 1, '复用现有会话时不重新准备锚点');
  const starts = m.patrolLogs.filter((line) => line.includes('已启动 Herdr 命名锚点 ta'));
  assert.equal(starts.length, 1);
  assert.ok(starts[0].includes('cwd=/tmp/cron-tasks'));
  assert.ok(m.patrolLogs.some((line) => line.includes('标题设置失败')
    && line.includes('send failed') && line.includes('不影响任务预热')));
});

test('cmdRun does not prepare the anchor when adopting an existing Claude terminal', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  m.alive.add(777);
  m.deps.findHerdrOrphan = () => ({ pid: 777, procStart: 'start-777', herdr: 't7' });
  m.deps.ensureHerdrAnchor = () => assert.fail('认领既有终端不属于新启动 Claude');
  assert.equal(await m.patrol(), true);
  assert.equal(m.spawns.length, 0);
  assert.equal(m.state()[m.WS]['00000002'].pid, 777);
});

test('cmdRun: no pending sessions means no extra scans or sleeps', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, []);
  assert.equal(await m.patrol(), true);
  assert.equal(m.polls(), 0);
  assert.equal(m.scans(), 1);
});

test('cmdRun: stamp write lost to a concurrent task-file change is skipped', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  const task = makeTask({ id: '00000002', prompt: '甲日报' });
  writeTaskFile(m.WS, [task]);
  m.claimAt(() => m.byTask.get('00000002'), 1, 'sid-A');
  // 巡逻第三步是第 1 次 loadTaskDoc；盖印收尾是第 2 次——在它 stat 之后、
  // rename 之前改写文件，逼 mtime 乐观检测撞车。
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  // loadTaskDoc 三次：巡逻 readTasks、巡逻第三步维护、盖印收尾维护。
  let loads = 0;
  const origLoad = m.deps.loadTaskDoc;
  m.deps.loadTaskDoc = (f) => {
    loads += 1;
    if (loads === 3) writeTaskFile(m.WS, [task]);
    return origLoad(f);
  };
  assert.equal(await m.patrol(), true);
  assert.ok(lines.some((l) => l.includes('盖印暂缓')));
  // 认亲回填不依赖写盘：state 已认到，但任务文件没被盖。
  assert.equal(sidOf(m, '00000002'), undefined);
  assert.equal(m.state()[m.WS]['00000002'].sessionId, 'sid-A');
});

test('cmdRun requires Herdr before taking the patrol lock', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  m.deps.findHerdr = () => null;
  m.deps.acquireRunLock = () => assert.fail('缺少必需依赖时不应开始巡检');
  await assert.rejects(m.patrol(), (e) => e.code === 2
    && e.message.includes('Herdr'));
});

test('cmdRun skipped when the lock is held elsewhere', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  m.deps.acquireRunLock = () => null;
  const lines = [];
  m.deps.log = (msg) => lines.push(msg);
  assert.equal(await m.patrol(), false);
  assert.ok(lines.some((l) => l.includes('已有一轮巡检')));
});

// ---- kept 过滤：近期失败计数老化 ----

test('recent fails counts survive within cooldown window and expire past it', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  m.hooks.set('00000002', { failSpawn: true });
  await m.patrol();
  assert.equal(m.state()[m.WS]['00000002'].fails, 1);
  // 超过冷却窗口：失败计数自动清除（任务改为远期，不再在窗口内）。
  writeTaskFile(m.WS, [makeTask({
    id: '00000002', cron: '30 3 1 1 *',
  })]);
  const st = m.state();
  st[m.WS]['00000002'].startedAt = Math.floor(Date.now() / 1000) - COOLDOWN_SECONDS - 1;
  writeJson(m.deps.paths.statePath, st);
  await m.patrol();
  assert.equal(m.state()[m.WS]?.['00000002'], undefined);
});

test('expired dead fails do not carry over when the task re-enters the warmup window', async (t) => {
  const m = await setupMachine(t);
  m.bucket['00000001'] = {
    ws: m.WS,
    taskId: '00000001',
    pid: null,
    startedAt: T0 - COOLDOWN_SECONDS - 10,
    fails: FAIL_LIMIT - 1,
  };
  writeTaskFile(m.WS, [makeTask({ id: '00000001' })]);
  m.hooks.set('00000001', { failSpawn: true });

  await m.patrol(T0);

  assert.equal(m.bucket['00000001'].fails, 1, '过期失败计数归零，本次失败从 1 重新起算');
  assert.equal(m.bucket['00000001'].cooldownUntil, undefined);
});

test('expired cooldown entry is dropped from persisted state when outside window', async (t) => {
  const m = await setupMachine(t, { realDiscover: true });
  writeTaskFile(m.WS, [makeTask({ id: '00000002' })]);
  m.hooks.set('00000002', { failSpawn: true });
  for (let i = 0; i < FAIL_LIMIT; i += 1) await m.patrol();
  const cooled = m.state()[m.WS]['00000002'];
  assert.ok(cooled.cooldownUntil > 0);
  assert.ok(Number.isFinite(cooled.startedAt));

  // 冷却到期且任务改为远期：不再滞留在 state 中。
  writeTaskFile(m.WS, [makeTask({ id: '00000002', cron: '30 3 1 1 *' })]);
  const st = m.state();
  st[m.WS]['00000002'].cooldownUntil = Math.floor(Date.now() / 1000) - 1;
  writeJson(m.deps.paths.statePath, st);
  await m.patrol();
  assert.equal(m.state()[m.WS]?.['00000002'], undefined);
});

// ---- 真实巡检锁（进程探测打桩，不发真实信号）----

function lockFixture(t) {
  const tmp = mkTmp(t);
  const deps = mockDeps(t);
  deps.paths = tmpPaths(tmp);
  const living = new Set([process.pid]);
  const starts = new Map([[process.pid, 'self-start']]);
  deps.alive = (pid) => living.has(pid);
  deps.procStartedAt = (pid) => starts.get(pid) ?? null;
  const lockPath = path.join(deps.paths.dataDir, 'run.lock');
  const writeLock = (value) => {
    const text = typeof value === 'string' ? value : JSON.stringify(value);
    fs.writeFileSync(lockPath, text);
  };
  return { lockPath, living, starts, writeLock };
}

test('run lock enforces mutual exclusion and releases its own token', (t) => {
  const { lockPath } = lockFixture(t);
  const first = acquireRunLock();
  assert.equal(typeof first.token, 'string');
  assert.equal(acquireRunLock(), null);
  releaseRunLock(first);
  assert.equal(fs.existsSync(lockPath), false);
  const second = acquireRunLock();
  assert.ok(second);
  assert.notEqual(second.token, first.token);
  releaseRunLock(second);
  assert.equal(fs.existsSync(lockPath), false);
});

test('run lock detects an unrelated live process reusing the holder pid', (t) => {
  const { lockPath, living, starts, writeLock } = lockFixture(t);
  const pid = 4242;
  living.add(pid);
  starts.set(pid, 'replacement-process');
  writeLock({ pid, procStart: 'dead-holder', token: 'old-token' });
  const handle = acquireRunLock();
  assert.ok(handle, '指纹不同说明是 pid 复用，旧锁可回收');
  assert.ok(living.has(pid), '清锁不碰那个无关活进程');
  assert.equal(readJson(lockPath).token, handle.token);
  releaseRunLock(handle);
});

test('run lock gives a fresh empty file an initialization grace period', (t) => {
  const { lockPath, writeLock } = lockFixture(t);
  writeLock('');
  assert.equal(acquireRunLock(), null);
  assert.equal(fs.readFileSync(lockPath, 'utf-8'), '', '新空锁不能立刻被删');
  const old = new Date(Date.now() - 11_000);
  fs.utimesSync(lockPath, old, old);
  const handle = acquireRunLock();
  assert.ok(handle, '超过初始化宽限的半成品才可清理');
  releaseRunLock(handle);
});

test('run lock does not unlink a fresh empty replacement with identical text', (t) => {
  const { lockPath, writeLock } = lockFixture(t);
  writeLock('');
  const old = new Date(Date.now() - 11_000);
  fs.utimesSync(lockPath, old, old);

  // 初次读到 stale 空锁后、删除前，另一个持有者删掉它并创建了新的空锁。
  // 新锁尚未写入 token，文本与旧锁相同；inode/mtime 必须阻止误删。
  const originalRead = fs.readFileSync;
  let reads = 0;
  fs.readFileSync = function (file, ...args) {
    if (file === lockPath && ++reads === 2) {
      fs.unlinkSync(lockPath);
      const fd = fs.openSync(lockPath, 'wx', 0o600);
      fs.closeSync(fd);
    }
    return originalRead.call(this, file, ...args);
  };
  let handle;
  try {
    handle = acquireRunLock();
  } finally {
    fs.readFileSync = originalRead;
  }
  assert.equal(handle, null, '新空锁不是初次快照里的 stale 文件，本轮应放弃抢锁');
  assert.equal(fs.readFileSync(lockPath, 'utf-8'), '');
});

test('run lock reclaims a dead holder', (t) => {
  const { writeLock } = lockFixture(t);
  writeLock({ pid: 4242, procStart: 'dead-holder', token: 'old-token' });
  const handle = acquireRunLock();
  assert.ok(handle);
  releaseRunLock(handle);
});

test('run lock keeps a live lock when process identity is unreadable', (t) => {
  const { lockPath, living, writeLock } = lockFixture(t);
  living.add(4242); // starts 故意没有当前指纹。
  writeLock({ pid: 4242, procStart: 'recorded-start', token: 'old-token' });
  assert.equal(acquireRunLock(), null);
  assert.equal(readJson(lockPath).token, 'old-token');
});

test('run lock refuses to create a lock without its own fingerprint', (t) => {
  const { lockPath, starts } = lockFixture(t);
  starts.delete(process.pid);
  assert.throws(() => acquireRunLock(), /不能安全创建巡检锁/);
  assert.equal(fs.existsSync(lockPath), false, '无指纹时不能留下未来的自锁');
});

test('releaseRunLock refuses to unlink a replacement token', (t) => {
  const { lockPath } = lockFixture(t);
  const first = acquireRunLock();
  fs.unlinkSync(lockPath);
  fs.writeFileSync(lockPath, JSON.stringify({
    pid: 4242, procStart: 'other-start', token: 'replacement-token',
  }));
  releaseRunLock(first);
  assert.equal(readJson(lockPath).token, 'replacement-token');
  releaseRunLock({ lockPath, token: 'replacement-token' });
  assert.equal(fs.existsSync(lockPath), false);
});
