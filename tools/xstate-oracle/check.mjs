// Runs every case under cases/ through run.mjs and fails when an outcome
// differs from the one recorded in the case, or when a case's stated verdict
// no longer follows from its expectations. Expectations read the outcome as
// the runtime gives it. The recordings were made under Node and are compared
// whole there; under another runtime they are compared with the engine's
// wording taken out of every error text (errors.mjs). See README.md.
//
//   node check.mjs                  check every case
//   node check.mjs cases/x [...]    check the named case files or folders only
//   node check.mjs --record [...]   write the outcomes into the cases (Node only)
//   node check.mjs --verdicts FILE  also write a summary of every verdict
//   node check.mjs --explain [...]  also print every run whose expectation fails

import { spawnSync } from 'node:child_process';
import { readFileSync, writeFileSync, readdirSync, statSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import { errorKind, runtimeIsNode, withoutEngineWording } from './errors.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));

const args = process.argv.slice(2);
const record = args.includes('--record');
const explain = args.includes('--explain');
const verdictsAt = args.indexOf('--verdicts');
const verdictsFile = verdictsAt >= 0 ? args[verdictsAt + 1] : undefined;
const named = args.filter((a, i) => !a.startsWith('--') && (verdictsAt < 0 || i !== verdictsAt + 1));

// Under Node a recording is compared whole; under another runtime, whose
// engine words its own errors differently, without the engine's wording.
const wholeText = runtimeIsNode();
if (record && !wholeText) {
  console.error('check.mjs: --record writes the recordings, which are made under Node; run it with node');
  process.exit(2);
}

function walk(dir) {
  const found = [];
  for (const entry of readdirSync(dir).sort()) {
    const full = path.join(dir, entry);
    if (statSync(full).isDirectory()) {
      found.push(...walk(full));
    } else if (entry.endsWith('.json')) {
      found.push(full);
    }
  }
  return found;
}

function canonical(value) {
  if (Array.isArray(value)) {
    return `[${value.map(canonical).join(',')}]`;
  }
  if (value !== null && typeof value === 'object') {
    return `{${Object.keys(value)
      .sort()
      .filter((k) => value[k] !== undefined)
      .map((k) => `${JSON.stringify(k)}:${canonical(value[k])}`)
      .join(',')}}`;
  }
  return JSON.stringify(value ?? null);
}

// Partial match of an expectation against an outcome. An object matches when
// each of its keys matches (integer keys index into arrays); an array matches
// element by element and in length; { "$contains": s } matches a string
// holding s; { "$kind": k } matches the text of an error the engine raised
// of kind k (errors.mjs); { "$absent": true } matches a missing value; { "$not": e }
// matches what e does not; { "$all": [e, ...] } matches what every e does;
// { "$has": e } matches an array with an element that e matches;
// anything else matches by equality.
function matches(expected, actual) {
  if (expected !== null && typeof expected === 'object' && !Array.isArray(expected)) {
    if ('$contains' in expected) {
      return typeof actual === 'string' && actual.includes(expected.$contains);
    }
    if ('$kind' in expected) {
      return typeof actual === 'string' && errorKind(actual) === expected.$kind;
    }
    if ('$absent' in expected) {
      return actual === undefined;
    }
    if ('$has' in expected) {
      return Array.isArray(actual) && actual.some((a) => matches(expected.$has, a));
    }
    if ('$all' in expected) {
      return expected.$all.every((e) => matches(e, actual));
    }
    if ('$not' in expected) {
      return !matches(expected.$not, actual);
    }
    if (actual === null || typeof actual !== 'object') {
      return false;
    }
    return Object.keys(expected).every((k) => matches(expected[k], actual[k]));
  }
  if (Array.isArray(expected)) {
    return (
      Array.isArray(actual) &&
      actual.length === expected.length &&
      expected.every((e, i) => matches(e, actual[i]))
    );
  }
  return canonical(expected) === canonical(actual);
}

const files = (named.length ? named : [path.join(here, 'cases')])
  .map((f) => path.resolve(f))
  .flatMap((f) => (statSync(f).isDirectory() ? walk(f) : [f]));
const cases = files.map((file) => ({ file, data: JSON.parse(readFileSync(file, 'utf8')) }));

const inputs = [];
for (const c of cases) {
  (c.data.runs ?? []).forEach((run, i) => {
    inputs.push({ ...run.input, id: `${path.relative(here, c.file)}#${i}` });
  });
}

const res = spawnSync(process.execPath, [path.join(here, 'run.mjs')], {
  input: inputs.map((i) => JSON.stringify(i)).join('\n') + '\n',
  encoding: 'utf8',
  maxBuffer: 1 << 28
});
if (res.status !== 0) {
  console.error(res.stderr);
  process.exit(2);
}
const outcomes = new Map(
  res.stdout
    .trim()
    .split('\n')
    .filter(Boolean)
    .map((l) => JSON.parse(l))
    .map((o) => [o.id, o])
);

let failures = 0;
const summary = [];
for (const c of cases) {
  const rel = path.relative(here, c.file);
  const runs = c.data.runs ?? [];
  let allHold = true;
  let changed = false;
  runs.forEach((run, i) => {
    const outcome = { ...outcomes.get(`${rel}#${i}`) };
    delete outcome.id;
    if (!matches(run.expect ?? {}, outcome)) {
      allHold = false;
      if (explain) {
        console.log(`EXPECT ${rel} run ${i} does not hold\n  expect:  ${canonical(run.expect)}\n  outcome: ${canonical(outcome)}`);
      }
    }
    const compared = wholeText ? outcome : withoutEngineWording(outcome, run.input);
    const recorded = wholeText ? run.recorded : withoutEngineWording(run.recorded, run.input);
    if (record) {
      if (canonical(recorded) !== canonical(compared)) {
        run.recorded = outcome;
        changed = true;
      }
    } else if (canonical(recorded) !== canonical(compared)) {
      failures++;
      console.log(`MOVED ${rel} run ${i}\n  recorded: ${canonical(run.recorded)}\n  now:      ${canonical(outcome)}`);
    }
  });
  const computed = runs.length === 0 ? 'NOT EXECUTABLE' : allHold ? 'CONFIRMED' : 'CONTRADICTED';
  if (c.data.verdict !== computed) {
    if (record) {
      console.log(`VERDICT ${rel}: stated ${c.data.verdict ?? '(none)'}, the runs give ${computed}`);
    } else {
      failures++;
      console.log(`VERDICT ${rel}: stated ${c.data.verdict}, the runs give ${computed}`);
    }
  }
  if (changed) {
    writeFileSync(c.file, JSON.stringify(c.data, null, 2) + '\n');
  }
  summary.push({
    id: c.data.id,
    source: c.data.source,
    claim: c.data.claim,
    verdict: c.data.verdict,
    computed,
    observed: c.data.observed,
    case: rel
  });
}

if (verdictsFile) {
  writeFileSync(verdictsFile, JSON.stringify(summary, null, 2) + '\n');
}
const counts = {};
for (const s of summary) {
  counts[s.verdict] = (counts[s.verdict] ?? 0) + 1;
}
console.log(`${cases.length} cases, ${inputs.length} runs; ${JSON.stringify(counts)}; ${failures} failures`);
process.exit(failures ? 1 : 0);
