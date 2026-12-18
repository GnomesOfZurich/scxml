// Runs XState machine configurations with the pinned XState and prints what
// happened, one JSON line per case. See README.md for the protocol.
//
// The only dependency is the xstate package installed beside this file. The
// script reads standard input, writes standard output and touches nothing
// else: no network, no file writes, no clock but XState's simulated one.

import { createInterface } from 'node:readline';
import { fileURLToPath, pathToFileURL } from 'node:url';
import path from 'node:path';

const here = path.dirname(fileURLToPath(import.meta.url));
const dist = path.join(here, 'node_modules', 'xstate', 'dist');

// Both builds are loaded by file path, so Node and Bun run the same file
// whatever export conditions the runtime sets by default.
const builds = {
  production: path.join(dist, 'xstate.cjs.mjs'),
  development: path.join(dist, 'xstate.development.cjs.mjs')
};
const loaded = {};

async function xstateBuild(name) {
  if (!(name in builds)) {
    throw new Error(`unknown build '${name}'`);
  }
  loaded[name] ??= await import(pathToFileURL(builds[name]).href);
  return loaded[name];
}

// JSON with object keys sorted at every depth, so output is byte-stable.
function canonical(value) {
  if (Array.isArray(value)) {
    return `[${value.map(canonical).join(',')}]`;
  }
  if (value !== null && typeof value === 'object') {
    const keys = Object.keys(value).sort();
    return `{${keys
      .filter((k) => value[k] !== undefined)
      .map((k) => `${JSON.stringify(k)}:${canonical(value[k])}`)
      .join(',')}}`;
  }
  if (value === undefined) {
    return 'null';
  }
  return JSON.stringify(value);
}

function errorText(err) {
  if (err instanceof Error) {
    return `${err.name}: ${err.message}`;
  }
  return String(err);
}

// A guard stand-in reads the case's guard table: true or false, or
// { "eventTypes": [...] } (true when the event's type is listed). A guard the
// table does not name is true.
function guardStandIn(name, table, log, spend) {
  return ({ event }) => {
    spend();
    log.push(name);
    const entry = table[name];
    if (entry === undefined) {
      return true;
    }
    if (typeof entry === 'boolean') {
      return entry;
    }
    if (entry && Array.isArray(entry.eventTypes)) {
      return entry.eventTypes.includes(event.type);
    }
    throw new Error(`guard table entry for '${name}' is not understood`);
  };
}

// Every string key answers with a stand-in except the names the case lists as
// missing, which read as not implemented, as in a machine given no such
// implementation.
function standInTable(make, missing) {
  return new Proxy(
    {},
    {
      get(_target, key) {
        if (typeof key !== 'string' || missing.includes(key)) {
          return undefined;
        }
        return make(key);
      },
      has(_target, key) {
        return typeof key === 'string' && !missing.includes(key);
      }
    }
  );
}

// The names of the actions and of the guards a machine configuration holds.
function namesIn(machine) {
  const names = { actions: new Set(), guards: new Set() };
  const name = (value, into) => {
    if (typeof value === 'string') {
      into.add(value);
    } else if (value && typeof value === 'object' && typeof value.type === 'string') {
      into.add(value.type);
    }
  };
  const walk = (value) => {
    if (Array.isArray(value)) {
      value.forEach(walk);
      return;
    }
    if (value === null || typeof value !== 'object') {
      return;
    }
    for (const [key, child] of Object.entries(value)) {
      if (key === 'actions' || key === 'entry' || key === 'exit') {
        (Array.isArray(child) ? child : [child]).forEach((item) => name(item, names.actions));
      } else if (key === 'guard') {
        name(child, names.guards);
      }
      walk(child);
    }
  };
  walk(machine);
  return names;
}

// A plain object with a stand-in as an own property for each name but the
// missing ones, as a user's object of implementations is: a name it does not
// hold reads as absent, or as the member a plain object inherits from
// Object.prototype. An own property is defined, never assigned, so that the
// name __proto__ becomes a property and not the prototype.
function plainTable(names, make, missing) {
  const table = {};
  for (const name of names) {
    if (!missing.includes(name)) {
      Object.defineProperty(table, name, {
        value: make(name),
        enumerable: true,
        writable: true,
        configurable: true
      });
    }
  }
  return table;
}

function comparePaths(a, b) {
  for (let i = 0; i < Math.min(a.length, b.length); i++) {
    if (a[i] !== b[i]) {
      return a[i] < b[i] ? -1 : 1;
    }
  }
  return a.length - b.length;
}

function stepRecord(label, snapshot, actions, guards, warnings, withPaths) {
  const record = {
    step: label,
    status: snapshot.status,
    value: snapshot.value,
    valueText: JSON.stringify(snapshot.value ?? null),
    nodes: (snapshot._nodes ?? []).map((n) => n.id).sort(),
    actions: actions.splice(0),
    guards: guards.splice(0)
  };
  if (withPaths) {
    // The key path of every active node from the root, sorted key by key
    // (a path before its extensions): ids can be renamed, key paths name
    // nodes the same way in any machine with the same tree.
    record.paths = (snapshot._nodes ?? []).map((n) => [...n.path]).sort(comparePaths);
  }
  if (snapshot.status === 'error') {
    record.error = errorText(snapshot.error);
  }
  if (snapshot.status === 'done' && snapshot.output !== undefined) {
    record.output = snapshot.output;
  }
  if (warnings.length) {
    record.warnings = warnings.splice(0);
  }
  return record;
}

// A step is an event type, an event object, or a control step: an object
// without "type" holding "advance" (move the simulated clock) or "stop"
// (stop the actor).
function controlStep(step) {
  if (step && typeof step === 'object' && !('type' in step)) {
    if ('advance' in step) {
      return { advance: step.advance };
    }
    if ('stop' in step) {
      return { stop: true };
    }
  }
  return undefined;
}

function stepLabel(step) {
  return controlStep(step) ?? step;
}

async function runCase(input) {
  const out = { id: input.id ?? null };
  const lib = await xstateBuild(input.build ?? 'production');
  const actions = [];
  const guards = [];
  const warnings = [];
  const guardTable = input.guards ?? {};
  // A step that runs more guards and actions than the budget is stopped by
  // the stand-in that goes over it, which XState reports as an error: a
  // machine that loops in one macrostep ends instead of running forever.
  const budget = input.budget ?? 100000;
  let spent = 0;
  const spend = () => {
    spent += 1;
    if (spent > budget) {
      throw new Error(`the step ran more than ${budget} guards and actions`);
    }
  };
  const makeAction = (name) => (_args, params) => {
    spend();
    actions.push(params === undefined ? name : { type: name, params });
  };
  const makeGuard = (name) => guardStandIn(name, guardTable, guards, spend);
  const missingActions = input.missingActions ?? [];
  const missingGuards = input.missingGuards ?? [];
  if (input.implementations !== undefined && input.implementations !== 'plain') {
    throw new Error(`unknown implementations '${input.implementations}'`);
  }
  const plain = input.implementations === 'plain' ? namesIn(input.machine) : undefined;
  const implementations = {
    actions: plain
      ? plainTable(plain.actions, makeAction, missingActions)
      : standInTable(makeAction, missingActions),
    guards: plain
      ? plainTable(plain.guards, makeGuard, missingGuards)
      : standInTable(makeGuard, missingGuards),
    delays: input.delays ?? {}
  };

  const originalWarn = console.warn;
  const originalError = console.error;
  console.warn = (...args) => warnings.push(args.map(String).join(' '));
  console.error = (...args) => warnings.push(args.map(String).join(' '));
  try {
    let machine;
    try {
      machine = lib.createMachine(input.machine, implementations);
    } catch (err) {
      out.error = errorText(err);
      out.at = 'createMachine';
      return out;
    }
    const clock = new lib.SimulatedClock();
    const actor = lib.createActor(machine, { clock });
    // An observer with an error handler keeps XState from rethrowing an
    // actor error on a timer, which would end this process.
    actor.subscribe({ error: () => {} });
    spent = 0;
    try {
      actor.start();
    } catch (err) {
      out.error = errorText(err);
      out.at = 'start';
      return out;
    }
    const steps = [stepRecord('start', actor.getSnapshot(), actions, guards, warnings, input.paths)];
    for (const step of input.events ?? []) {
      let thrown;
      spent = 0;
      try {
        const control = controlStep(step);
        if (control?.advance !== undefined) {
          clock.increment(control.advance);
        } else if (control?.stop) {
          actor.stop();
        } else {
          actor.send(typeof step === 'string' ? { type: step } : step);
        }
      } catch (err) {
        thrown = errorText(err);
      }
      const record = stepRecord(stepLabel(step), actor.getSnapshot(), actions, guards, warnings, input.paths);
      if (thrown !== undefined) {
        record.thrown = thrown;
      }
      steps.push(record);
    }
    out.steps = steps;
    return out;
  } finally {
    console.warn = originalWarn;
    console.error = originalError;
  }
}

const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of lines) {
  if (!line.trim()) {
    continue;
  }
  let input;
  try {
    input = JSON.parse(line);
  } catch (err) {
    process.stdout.write(`${canonical({ id: null, error: `bad input line: ${errorText(err)}`, at: 'input' })}\n`);
    continue;
  }
  let result;
  try {
    result = await runCase(input);
  } catch (err) {
    result = { id: input.id ?? null, error: errorText(err), at: 'runner' };
  }
  process.stdout.write(`${canonical(result)}\n`);
}
