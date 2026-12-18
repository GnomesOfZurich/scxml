// Proves the runner on machines whose behaviour is beyond doubt. Run with
// `node test.mjs` (or bun) from this folder; exits non-zero on a failure.

import { spawnSync } from 'node:child_process';
import { mkdirSync, rmdirSync, unlinkSync, writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import os from 'node:os';
import path from 'node:path';
import assert from 'node:assert/strict';
import { ENGINE_CAUSE, errorKind, errorWithoutWording, runtimeIsNode, withoutEngineWording } from './errors.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));

function run(cases) {
  const input = cases.map((c) => JSON.stringify(c)).join('\n') + '\n';
  const res = spawnSync(process.execPath, [path.join(here, 'run.mjs')], {
    input,
    encoding: 'utf8'
  });
  assert.equal(res.status, 0, res.stderr);
  return { text: res.stdout, lines: res.stdout.trim().split('\n').map((l) => JSON.parse(l)) };
}

const cases = [
  {
    id: 'toggle',
    machine: {
      id: 't',
      initial: 'off',
      states: { off: { on: { FLIP: 'on' } }, on: { on: { FLIP: 'off' } } }
    },
    events: ['FLIP', 'NOTHING', 'FLIP']
  },
  {
    id: 'action-order',
    machine: {
      id: 'o',
      initial: 'a',
      entry: 'enRoot',
      states: {
        a: { entry: 'enA', exit: 'exA', on: { GO: { target: 'b', actions: ['t1', { type: 't2', params: { n: 1 } }] } } },
        b: { entry: 'enB' }
      }
    },
    events: ['GO']
  },
  {
    id: 'guards',
    machine: {
      id: 'g',
      initial: 'a',
      states: {
        a: { on: { GO: [{ target: 'no', guard: 'never' }, { target: 'yes', guard: 'onlyGo' }] } },
        no: {},
        yes: {}
      }
    },
    guards: { never: false, onlyGo: { eventTypes: ['GO'] } },
    events: ['GO']
  },
  {
    id: 'clock',
    machine: {
      id: 'c',
      initial: 'wait',
      states: { wait: { after: { 100: 'late' } }, late: {} }
    },
    events: [{ advance: 99 }, { advance: 1 }]
  },
  {
    id: 'parallel',
    machine: {
      id: 'p',
      type: 'parallel',
      states: {
        r2: { initial: 'x', states: { x: { on: { E: 'y' } }, y: {} } },
        r1: { initial: 'u', states: { u: {} } }
      }
    },
    events: ['E'],
    paths: true
  },
  {
    id: 'final',
    machine: {
      id: 'f',
      initial: 'a',
      states: { a: { on: { END: 'z' } }, z: { type: 'final' } },
      output: { ok: true }
    },
    events: ['END']
  },
  {
    id: 'stop',
    machine: { id: 's', initial: 'a', exit: 'exRoot', states: { a: { exit: 'exA' } } },
    events: [{ stop: true }]
  },
  {
    id: 'budget',
    machine: { id: 'l', initial: 'a', states: { a: { always: { target: 'b', guard: 'g' } }, b: { always: { target: 'a', guard: 'g' } } } },
    budget: 50
  },
  {
    id: 'bad-target',
    machine: { id: 'b', initial: 'a', states: { a: { on: { GO: 'nowhere' } } } }
  },
  {
    id: 'missing-guard',
    machine: { id: 'm', initial: 'a', states: { a: { on: { GO: { target: 'b', guard: 'g' } } }, b: {} } },
    missingGuards: ['g'],
    events: ['GO']
  }
];

const first = run(cases);
const second = run(cases);
assert.equal(first.text, second.text, 'output is not deterministic');
for (const line of first.text.trim().split('\n')) {
  const keys = Object.keys(JSON.parse(line));
  assert.deepEqual(keys, [...keys].sort(), 'top-level keys are not sorted');
}

const byId = Object.fromEntries(first.lines.map((l) => [l.id, l]));
const pick = (id) => byId[id].steps.map((s) => ({ value: s.value, nodes: s.nodes, status: s.status, actions: s.actions }));

assert.deepEqual(pick('toggle'), [
  { value: 'off', nodes: ['t', 't.off'], status: 'active', actions: [] },
  { value: 'on', nodes: ['t', 't.on'], status: 'active', actions: [] },
  { value: 'on', nodes: ['t', 't.on'], status: 'active', actions: [] },
  { value: 'off', nodes: ['t', 't.off'], status: 'active', actions: [] }
]);
assert.deepEqual(byId.toggle.steps.map((s) => s.step), ['start', 'FLIP', 'NOTHING', 'FLIP']);

assert.deepEqual(byId['action-order'].steps[0].actions, ['enRoot', 'enA']);
assert.deepEqual(byId['action-order'].steps[1].actions, ['exA', 't1', { type: 't2', params: { n: 1 } }, 'enB']);

assert.equal(byId.guards.steps[1].value, 'yes');
assert.deepEqual(byId.guards.steps[1].guards, ['never', 'onlyGo']);

assert.deepEqual(byId.clock.steps.map((s) => s.value), ['wait', 'wait', 'late']);
assert.deepEqual(byId.clock.steps[1].step, { advance: 99 });

assert.deepEqual(byId.parallel.steps[0].nodes, ['p', 'p.r1', 'p.r1.u', 'p.r2', 'p.r2.x']);
assert.deepEqual(byId.parallel.steps[1].value, { r2: 'y', r1: 'u' });
assert.equal(byId.parallel.steps[1].valueText, '{"r2":"y","r1":"u"}');
assert.deepEqual(byId.parallel.steps[1].paths, [[], ['r1'], ['r1', 'u'], ['r2'], ['r2', 'y']]);
assert.equal(byId.toggle.steps[0].paths, undefined);

assert.equal(byId.final.steps[1].status, 'done');
assert.deepEqual(byId.final.steps[1].output, { ok: true });

assert.equal(byId.stop.steps[1].status, 'stopped');
assert.deepEqual(byId.stop.steps[1].step, { stop: true });

assert.equal(byId.budget.steps[0].status, 'error');
assert.match(byId.budget.steps[0].error, /more than 50 guards and actions/);

assert.equal(byId['bad-target'].at, 'createMachine');
assert.match(byId['bad-target'].error, /nowhere/);
assert.equal(byId['bad-target'].steps, undefined);

assert.equal(byId['missing-guard'].steps[1].status, 'error');
assert.match(byId['missing-guard'].steps[1].error, /Guard 'g' is not implemented/);

// The development build is selectable per case and warns where production
// is silent.
const dev = run([
  {
    id: 'dev',
    build: 'development',
    machine: { id: 'd', initial: 'a', states: { a: { on: { 'a.*.*': 'b' } }, b: {} } },
    events: ['a.x.y']
  }
]);
assert.ok(dev.lines[0].steps[1].warnings?.some((w) => /a\.\*\.\*/.test(w)), JSON.stringify(dev.lines[0]));

// A plain table of implementations holds a stand-in as an own property, and
// a name left out reads as in a user's object: a property of
// Object.prototype is found there, where the default table answers nothing.
const guarded = { id: 'p', initial: 'a', states: { a: { on: { GO: { guard: 'toString', target: 'b' } } }, b: {} } };
const plain = run([
  { id: 'own', implementations: 'plain', machine: guarded, guards: { toString: false }, events: ['GO'] },
  { id: 'inherited', implementations: 'plain', missingGuards: ['toString'], machine: guarded, events: ['GO'] },
  { id: 'unanswered', missingGuards: ['toString'], machine: guarded, events: ['GO'] },
  { id: 'unknown', implementations: 'other', machine: guarded, events: [] }
]);
const plainById = Object.fromEntries(plain.lines.map((l) => [l.id, l]));
assert.equal(plainById.own.steps[1].value, 'a');
assert.deepEqual(plainById.own.steps[1].guards, ['toString']);
assert.equal(plainById.inherited.steps[1].value, 'b');
assert.deepEqual(plainById.inherited.steps[1].guards, []);
assert.equal(plainById.unanswered.steps[1].status, 'error');
assert.match(plainById.unanswered.steps[1].error, /Unable to evaluate guard 'toString'/);
assert.equal(plainById.unknown.at, 'runner');
assert.match(plainById.unknown.error, /unknown implementations 'other'/);

// What check.mjs compares holds no wording of the engine: an error the
// engine raised by its kind, XState's message about a guard that is a
// function of the engine without the engine's message, and every other
// text whole. The two machines fail inside the engine; their compared form
// is the same under Node and Bun.
const engine = run([
  {
    id: 'engine-guard',
    implementations: 'plain',
    missingGuards: ['hasOwnProperty'],
    machine: { id: 'm', initial: 'a', states: { a: { on: { GO: { guard: 'hasOwnProperty', target: 'b' } } }, b: {} } },
    events: ['GO']
  },
  {
    id: 'engine-action',
    implementations: 'plain',
    missingActions: ['__defineGetter__'],
    machine: { id: 'm', initial: 'a', states: { a: { entry: '__defineGetter__' } } },
    events: []
  }
]);
const engineById = Object.fromEntries(engine.lines.map((l) => [l.id, l]));
const guardRun = withoutEngineWording(engineById['engine-guard'], { implementations: 'plain', missingGuards: ['hasOwnProperty'] });
assert.equal(
  guardRun.steps[1].error,
  `Error: Unable to evaluate guard 'hasOwnProperty' in transition for event 'GO' in state node 'm.a':\n${ENGINE_CAUSE}`
);
assert.equal(withoutEngineWording(engineById['engine-action'], {}).steps[0].error, 'TypeError');
assert.equal(errorWithoutWording('RangeError: Maximum call stack size exceeded.', {}), 'RangeError');
assert.equal(errorWithoutWording("Error: Child state node '#x' does not exist on machine 'm'", {}), "Error: Child state node '#x' does not exist on machine 'm'");
const ownCause = "Error: Unable to evaluate guard 'g' in transition for event 'GO' in state node 'm.a':\nGuard 'g' is not implemented.'.";
assert.equal(errorWithoutWording(ownCause, { missingGuards: ['g'] }), ownCause);
assert.equal(errorWithoutWording('a thrown string', {}), 'a thrown string');
const keyed = withoutEngineWording({ value: JSON.parse('{"__proto__": "x"}'), thrown: 'TypeError: t' }, {});
assert.deepEqual(Object.keys(keyed.value), ['__proto__']);
assert.equal(keyed.thrown, 'TypeError');

// check.mjs on cases written here, around the run of the engine-action
// machine. Expectations read the error text as the runtime gives it, and
// `$kind` names the kind of an error the engine raised. Under Node, which
// made the recordings, a recording whose error text differs from the
// outcome's in the engine's wording alone has moved; under another runtime
// the engine's wording is not compared.
const actionInput = {
  implementations: 'plain',
  missingActions: ['__defineGetter__'],
  machine: { id: 'm', initial: 'a', states: { a: { entry: '__defineGetter__' } } },
  events: []
};
const actionOutcome = { ...engineById['engine-action'] };
delete actionOutcome.id;
const actionError = actionOutcome.steps[0].error;
assert.equal(errorKind(actionError), 'TypeError');
assert.equal(errorKind('RangeError: Maximum call stack size exceeded.'), 'RangeError');
assert.equal(errorKind("Error: Child state node '#x' does not exist on machine 'm'"), undefined);
assert.equal(errorKind('TypeError'), undefined);
const reworded = structuredClone(actionOutcome);
reworded.steps[0].error = 'TypeError: a wording no engine gives';

const scratch = path.join(os.tmpdir(), `xstate-oracle-test-${process.pid}`);
mkdirSync(scratch);
function checkCase(name, runs, verdict) {
  const file = path.join(scratch, `${name}.json`);
  writeFileSync(file, JSON.stringify({ id: name, verdict, runs }));
  const res = spawnSync(process.execPath, [path.join(here, 'check.mjs'), file], { encoding: 'utf8' });
  unlinkSync(file);
  return res;
}
const errorAt0 = (error) => ({ steps: { 0: { status: 'error', error } } });
const checks = [
  // The expectation reads the whole text, so the kind alone is not it.
  ['kind-alone', [{ input: actionInput, expect: errorAt0('TypeError'), recorded: actionOutcome }], 'CONTRADICTED', 0],
  ['kind-named', [{ input: actionInput, expect: errorAt0({ $kind: 'TypeError' }), recorded: actionOutcome }], 'CONFIRMED', 0],
  ['other-kind', [{ input: actionInput, expect: errorAt0({ $kind: 'RangeError' }), recorded: actionOutcome }], 'CONTRADICTED', 0],
  ['whole-text', [{ input: actionInput, expect: errorAt0(actionError), recorded: actionOutcome }], 'CONFIRMED', 0],
  ['reworded', [{ input: actionInput, expect: {}, recorded: reworded }], 'CONFIRMED', runtimeIsNode() ? 1 : 0]
];
const wrong = [];
try {
  for (const [name, runs, verdict, status] of checks) {
    const res = checkCase(name, runs, verdict);
    if (res.status !== status || (status !== 0 && !/^MOVED /m.test(res.stdout))) {
      wrong.push(`check.mjs on ${name}: status ${res.status}, expected ${status}\n${res.stdout}${res.stderr}`);
    }
  }
} finally {
  rmdirSync(scratch);
}
assert.deepEqual(wrong, []);

console.log(`runner test: ${cases.length + 1 + plain.lines.length + engine.lines.length + checks.length} cases passed`);
