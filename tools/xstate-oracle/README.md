# XState oracle

A pinned copy of XState, executed, as the judge of the crate's XState bridge
(`src/xstate/`, feature `xstate`). Every statement about what XState does is
checked here by running XState, not by reading it. This folder is not part of
the published crate.

## Install

Needs Node (22 or later) or Bun, and Bun to install.

```sh
cd tools/xstate-oracle
bun install --frozen-lockfile
```

`package.json` names one dependency, `xstate`, at one exact version, and the
committed `bun.lock` holds its checksum. The package has no dependencies and
no install scripts; `trustedDependencies` is empty, so no lifecycle script of
any package runs. `bunfig.toml` sets `minimumReleaseAge` to seven days: when
the pinned version is changed, bun refuses to resolve a release younger than
that. It does not check a version the lockfile already holds.

To move to another XState version, change the version in `package.json`, run
`bun install`, then `node check.mjs`: every case whose outcome moved is
printed.

## Run

```sh
node run.mjs < cases.jsonl     # or: bun run.mjs < cases.jsonl
node test.mjs                  # proves the runner itself
node check.mjs                 # runs the regression suite under cases/
```

Nothing is fetched at run time; `run.mjs` imports only `xstate` and Node's own
modules.

## Protocol

Input: one JSON object per line.

| key | meaning |
| --- | --- |
| `id` | copied to the output line |
| `machine` | an XState machine configuration, passed to `createMachine` |
| `events` | steps, in order: an event type (string), an event object (`{"type": ...}`), `{"advance": ms}` to move XState's simulated clock forward by `ms`, or `{"stop": true}` to stop the actor |
| `guards` | optional guard table: name to `true`, `false`, or `{"eventTypes": [...]}` (true when the event's type is listed). A guard the table does not name is true |
| `missingGuards`, `missingActions` | optional names left unimplemented |
| `implementations` | optional `"plain"`: the stand-ins are own properties of a plain object, one for each action and guard name the machine holds, as a user's object of implementations is. A name left unimplemented then reads as it does there: absent, or the member a plain object inherits from `Object.prototype`. Without the key every name is answered by a stand-in and a missing one by nothing |
| `delays` | optional named delays, name to milliseconds, passed as implementations |
| `paths` | optional `true`: each step also gets `paths`, the key path of every active node from the root (an array of keys), sorted key by key, a path before its extensions |
| `budget` | optional: the most guards and actions one step may run (default 100000); the stand-in that goes over it throws, so a machine that loops within one step ends with status `error` |
| `build` | `production` (default) or `development`: which XState build runs the case. The development build adds warnings and a few checks |

Every action named in the machine is given a stand-in that records its name
(or `{"type", "params"}` when it has params) in the order XState runs it.
Every guard is given a stand-in that records its name when evaluated and
answers from the guard table. Delayed transitions run on XState's
`SimulatedClock`, never on real time.

Output: one JSON line per input line, object keys sorted.

- `{"id", "error", "at"}` when `createMachine` (`at: "createMachine"`) or the
  actor's start (`at: "start"`) throws.
- Otherwise `{"id", "steps"}`, one step for the start and one for each input
  step, each with:
  - `step`: the input step (`"start"` for the first);
  - `status`: the snapshot's status (`active`, `done`, `error`);
  - `value`: the state value; `valueText`: the same value as XState orders
    its keys (region order is observable, so it is kept here unsorted);
  - `nodes`: the ids of the active state nodes, sorted;
  - `actions`: the actions run since the previous step, in order;
  - `guards`: the guards evaluated since the previous step, in order;
  - `error` when the status is `error`; `output` when the machine is done
    with output; `thrown` when sending the step threw; `warnings` when the
    build wrote to `console.warn` or `console.error` during the step.

The output is a function of the input: no timestamps, no session ids.

## Cases

`cases/` holds what XState does at the pinned version, one JSON file per
claim about XState:

```json
{
  "id": "short id of the claim",
  "source": "where the claim was made",
  "claim": "the claim, in one sentence",
  "verdict": "CONFIRMED | CONTRADICTED | NOT EXECUTABLE",
  "observed": "what XState did, in words",
  "runs": [
    { "input": { "machine": {}, "events": [] }, "expect": {}, "recorded": {} }
  ]
}
```

`expect` is what the claim says the outcome is, as a partial match: object
keys must match (integer keys index into arrays), arrays match whole,
`{"$contains": "text"}` matches a string holding the text,
`{"$kind": "TypeError"}` the text of an error the engine raised of that kind
(see "Errors"), `{"$absent": true}` a missing value, `{"$not": e}` anything
`e` does not match,
`{"$all": [e, ...]}` what every `e` matches and `{"$has": e}` an array with
an element that `e` matches. The verdict is
CONFIRMED when every run's expectation holds, CONTRADICTED when one does not,
and NOT EXECUTABLE when the case has no runs (`observed` says why).

`recorded` is the whole outcome at the pinned version. `node check.mjs` fails
when an outcome differs from its recording or when a verdict no longer follows
from the expectations. `node check.mjs --record cases/...` writes the outcomes
of the named cases into them, for new cases. It runs under Node only, the
runtime of the recordings. It prints a verdict that does not follow and leaves
the stated one to be corrected by hand.
`node check.mjs --explain` prints each run whose expectation does not hold.
`node check.mjs --verdicts FILE` writes every case's id, claim, verdict and
file to FILE.

### Errors

The recordings were made under Node. An error's message is sometimes the
engine's and not XState's: V8 under Node and JavaScriptCore under Bun word
the same failure differently.

Expectations read every `error` and `thrown` text as the runtime gives it.
Most claims rest on wording both engines share (`is not iterable`,
`call stack`, `action.exec is not a function`) and say so with `$contains`.
Where the engines word one failure differently, the expectation names only
the kind of the error with `{"$kind": "TypeError"}`, which matches a text
that starts with that kind (`TypeError`, `RangeError`, `ReferenceError`,
`SyntaxError`, `EvalError` or `URIError`) and a colon.

Under Node, `check.mjs` compares each recording with the outcome whole, so a
crash that XState moves to another code path shows as moved even when the
kind of the error stays. Under another runtime it compares them in the form
`errors.mjs` gives, with the engine's wording taken out:

- an error the engine raised is compared by its kind alone;
- XState's message about a guard that threw copies the message of what the
  guard threw onto its second line; when the guard XState called is a method
  of `Object.prototype` (plain implementations, the guard left out), that
  line is the engine's and is replaced by `(a message of the engine)`;
- every other text, XState's own or the runner's, is compared whole.

`check.mjs` and `scripts/xstate-oracle.sh` therefore pass under Node and Bun
alike, and Node remains the runtime that catches a moved engine message.

## The bridge through the oracle

The Rust test `tests/xstate_oracle.rs` (feature `xstate`) runs when the
environment variable `SCXML_XSTATE_ORACLE` names a JavaScript runtime and this
folder, as `RUNTIME:FOLDER` (for example `node:tools/xstate-oracle`), and is
skipped with a printed reason otherwise. `scripts/xstate-oracle.sh` sets it
and runs the test. The test never installs anything. The script also runs
`tests/xstate_time.rs`, which measures elapsed time and is ignored in the
suite for that reason.

The round trip imports a machine with the strict importer, exports the chart
again, and runs both machines in XState over the same events; they must agree
at every step. Its subjects are the machines of the cases here, the example
files, named machines (one for one form each, with what the bridge must do
with it: carry it or refuse it under a given name) and generated machines.
The generated machines come in two sets: a first set from one seed, and a
second set of 2,000 machines from twenty seeds that were fixed before the
bridge was changed against the first set and are never changed. A difference
a machine of either set shows is a defect of the bridge. Each run writes a
report (`xstate-oracle-round-trip.json` and
`xstate-oracle-round-trip-second-set.json` in the target's `tmp` folder) with
the machines compared, the strict importer's refusals counted by name, how
many of the generated machines compared hold each form of the generator, and
every difference with its machine and events.

A further set is run without a change of code: set
`SCXML_XSTATE_ORACLE_SEEDS` beside the first variable to the number of
machines per seed, a colon, and the seeds in hexadecimal with commas between
them, for example `100:62c0c15cbccac7e5,70753575fc95f5fd`. The test
`round_trip_of_the_seeds_named` then runs that many machines from each seed
through the same comparison and writes
`xstate-oracle-round-trip-seeds-named.json`; without the variable it is
skipped. Seeds drawn after the last change of the bridge judge it on
machines it was not changed for.

`cases/bridge` holds the cases behind each form the bridge carries or refuses
by what XState does with it.

`tests/xstate_named/` (in the crate, so that the default tests read them
from the package's own files) holds named machines as data, each file a
list of `{name, expect, machine, sequences, guards}`: `machine` is the
machine as text, `sequences` the event sequences to run besides the
generated ones, `guards` the guard table, and `expect` either `Carried`
(the strict importer accepts the machine and its export runs alike in
XState) or `Refused: ` and the name of the refusal: its variant of
`ScxmlError`, with the value of its gap for `XStateMismatch` and its
quantity for `LimitExceeded` (`XStateMismatch::Delay`,
`LimitExceeded::JsonNesting`, `InvalidValue`). The round trip fails when
the bridge does otherwise with one of them.

`cases/interpreter` holds machines whose chart may run otherwise under SCXML
than the machine runs in XState, while the machine and its export run alike,
so that the round trip cannot tell. Each case records XState's run and, under
`for_the_interpreter`, the chart the bridge reads or was given and the
question to answer. `tests/xstate_interpreter/` (in the crate) holds a copy of
each, with the answer the crate's interpreter gives, so that the default
tests answer them without a runtime; the Rust test checks the copies against
these cases when the oracle is named.

With the feature `interpret`, the round trip also runs the chart of every
machine it compares in the crate's interpreter over the same sequences, and
compares that run with XState's run of the machine step by step. A sequence
whose runs differ at a step that shows none of the differences the test
states, each with its reason, fails it. `scripts/xstate-oracle.sh` runs the
test with that feature.
