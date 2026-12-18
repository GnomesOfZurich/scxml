# A Lean 4 model of the SCXML interpretation algorithm

This directory holds a definition, in Lean 4, of the core of the algorithm for SCXML interpretation of [Appendix D](https://www.w3.org/TR/2015/REC-scxml-20150901/#AlgorithmforSCXMLInterpretation) of the W3C Recommendation *State Chart XML (SCXML): State Machine Notation for Control Abstraction* (1 September 2015), over the chart as the crate's resolved IR holds it. It lies outside the crate's build: the package excludes this directory, and nothing here is compiled by Cargo.

Every definition is computable, so `#eval` runs a chart, and the examples are checked when the project builds.

## Building

The toolchain is pinned in `lean-toolchain` (Lean 4.37.0). With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake build
```

The project depends on nothing but Lean's own library. A build that succeeds has checked every proof and every `#guard` in `ScxmlCore/Examples.lean`, run the axiom audit (see "The proof") and built the oracle, `.lake/build/bin/scxml-oracle`. The gate matrix's step `lean-build`, which CI runs, uses `lake build --wfail`, which also fails on any warning the build logs, so that a `sorry` anywhere, in an `example` or a `#guard` too, fails it.

## What is modelled

- **The chart** (`ScxmlCore/Chart.lean`): states by position in document order, each with its parent, its children, its kind (atomic, compound, parallel, final, shallow or deep history), its default entry, the transitions it defines and, for a history state, its default; one table of transitions, each with its source, its event descriptors, a guard named by a string, its targets and its type (internal or external). The chart's initial list. Event descriptors match names by prefix of tokens (section 3.12.1).
- **Well-formedness** (`ScxmlCore/WellFormed.lean`): `Chart.WF`, a decidable predicate that every chart `resolve` accepts satisfies: positions in range, the tree in pre-order, the rules of each kind of state, history defaults whose replacement ends (a written default names a state, and no cycle of defaults can be reached from a history state, under any parent, a cycle whose defaults also name states included), and targets and initial lists that are legal state specifications as far as the rule names no history state.
- **The procedures of Appendix D** (`ScxmlCore/Algorithm.lean`): `getEffectiveTargetStates`, `getTransitionDomain` with `findLCCA`, `computeExitSet`, `addDescendantStatesToEnter`, `addAncestorStatesToEnter`, `computeEntrySet`, `isInFinalState`, `selectEventlessTransitions`, `selectTransitions` and `removeConflictingTransitions`.
- **Runs** (`ScxmlCore/Run.lean`): `exitStates` with the history record, `executeTransitionContent`, `enterStates` with done events, `microstep`, and the macrostep: eventless transitions to quiescence, then the internal events in order. `Chart.start` is the first entry and its macrostep; `Chart.step` one external event and its macrostep. `Chart.Reaches` is the set of configurations and records some run reaches, microstep by microstep, for any events and any guards; `Chart.Enters` the states some run enters.
- **The reachability closure** (`ScxmlCore/Closure.lean`): the six-clause closure the crate's validator computes, as rules (`Chart.InClosure`) and as the validator's search (`Chart.closure`), with the states it reports (`Chart.unreachable`).
- **A front end** (`ScxmlCore/Build.lean`): `build` turns a chart written as named state declarations into positions, as `resolve` lowers it.

## What is left out

- The data model, and with it every expression: a guard is a name, and the caller lists the guards that hold for a macrostep.
- Executable content, except `<raise>`: each block the algorithm runs (a transition's, a history default's, `onentry`, `onexit` and a compound state's `<initial>` content) keeps the events it raises, in order, because the internal queue drives the macrostep. `<send>`, `<assign>`, `<log>`, `<if>`, `<foreach>`, `<script>` and `<cancel>` are not modelled.
- Invocations, `<finalize>` and autoforward; external event queues and their I/O processors; done data; the error events.
- The crate's extensions: delayed transitions and quorums.
- The `onexit` content that `exitInterpreter` runs when a run halts.

## The oracle

`scxml-oracle` runs the model on a chart that `resolve` produced, so that the crate's interpreter and validator can be compared with it (`ScxmlOracle/`):

```sh
scxml-oracle [--bound N] CHART SCRIPT
```

- `CHART` is a file holding the IR's JSON envelope, layout 1, as `ResolvedChart::to_json_string` writes it. The oracle refuses a chart that holds what the model leaves out: an action other than `<raise>`, a delay, a quorum, an invocation, data, a chart script or done data. It reads the states, the transition table, the guard table and the raises, and computes every exit and entry set itself, never reading the ones the IR stores.
- `SCRIPT` is a file holding a JSON list of steps, each `{"event": <name or null>, "guards": [<guard text>, ...]}`. The first step is the start and takes no event; a later step with an event is one external event and its macrostep, and one with `null` the macrostep alone. A guard holds for the step's macrostep when its text, as the IR's guard table holds it, is listed.
- `--bound` bounds the microsteps of each macrostep (1000 when absent).

It writes one JSON object:

- `unreachable`: the ids of the states the six-clause closure leaves out, `Chart.unreachable`, in document order: what the validator reports Unreachable;
- `out_of_fuel`: whether the fuel of the effective targets or of the test for final states may run short on the chart (`Chart.fuelShort`);
- `steps`: an object for each step, with the configuration as sorted state ids, the history record (each history state's id with the ids it holds, in document order), the microsteps of the macrostep (the first entry is not counted), whether the run halted or hit the bound, and `out_of_fuel`, whether an entry or the macrostep of the step ran out of its fuel.

A run stops after the step that hits the bound or runs out of fuel. A step that ran out of fuel is not the algorithm's answer, and a caller compares nothing of a run that reports it. The exit status is 0 on success, 1 when an argument or a file cannot be read, 2 when the chart is outside the model or the script is malformed, and 3 when the chart fails `Chart.wf`.

The crate's test `tests/lean_oracle.rs`, ignored by default, runs generated charts, restricted to what the model holds, through the interpreter and through the oracle and compares them step by step, and compares the states `validate_all` reports Unreachable with the oracle's `unreachable`. Half the charts lose one transition in four, so that some states are unreachable and the validator has states to report. A case where the model reports that its fuel ran short fails:

```sh
(cd lean && lake build)
SCXML_LEAN_ORACLE=lean/.lake/build/bin/scxml-oracle \
    cargo test --features interpret,json --test lean_oracle -- --ignored
```

`SCXML_LEAN_ORACLE_CASES` sets the number of cases (256 by default) and `SCXML_LEAN_ORACLE_SEED` the generator's seed (0 by default).

CI runs both on every pull request, in the job "Lean model", as two steps of the gate matrix, with 500 cases from seed 0:

```sh
SCXML_LEAN_ORACLE_SEED=0 SCXML_LEAN_ORACLE_CASES=500 \
    scripts/gates/matrix.sh lean.results lean-build lean-oracle
```

The job installs the release `lean-toolchain` names from its archive, checked against the SHA-256 that `scripts/ci/install-lean.sh` pins, and fails unless the oracle test ran and passed (`scripts/ci/required-tests-lean.txt`).

### Stored cases

Every case on which the two sides differ is kept. When the test fails, the smallest case it found is written to `tests/lean_oracle/regressions/` as a JSON object:

- `note`: why it is kept; the test writes the difference it found;
- `statechart`: the chart as the crate's model serializes it, which `validate_all` reads;
- `chart`: the chart's IR in the JSON envelope, which the oracle reads and the interpreter runs; it must be the IR `resolve` gives for `statechart`;
- `script`: the script, as the oracle reads it;
- `refused`, for a control of a chart no side may run only: the name of the `ScxmlError` variant `resolve` refuses `statechart` with.

The file is named by a hash of its chart and script. Each run first replays every stored case, in the order of their names, and fails with every one on which the two sides no longer agree, before it draws a new case. A difference that is fixed leaves its case in place, so that it cannot come back. `SCXML_LEAN_ORACLE_REGRESSIONS` names another folder in place of `tests/lean_oracle/regressions/`. The test fails when the folder is missing or holds no stored case, and when the folder in the tree holds fewer than the six cases it starts with, so that a lost folder or a moved one cannot pass by replaying nothing.

The folder starts with cases the two sides agree on, as controls of what a broken model would get wrong: the smallest charts found on which three broken models differed from the interpreter (a deep history state recording as a shallow one, conflicting transitions all taken, and no done event for a parallel state whose regions are final), the chart of the reading "The domain is taken before the exits", and the chart of the reading "History states are replaced before the entry set is built": two history states whose defaults enter one state in each region of a parallel state, which a model that completes the parallel state after the first replacement enters with two states in one region.

It also holds one control of a refused chart: a history state whose written default `<transition>` names no target, targeted while nothing is recorded. The two sides once differed on it: the model found no effective target and changed nothing, and the interpreter entered the history state's parent without a child. Section 3.10.2 does not allow the chart, and the case pins that every side refuses it: `resolve` refuses the chart as `HistoryTransitionWithoutTarget`, `ResolvedChart::from_json` refuses the stored IR, and the oracle refuses that IR as failing `Chart.wf` (exit status 3).

## The proof

On every chart that `Chart.WF` admits, the six-clause closure the validator computes never omits a state some run enters. Four theorems state it:

- `Chart.enters_inClosure` (`ScxmlCore/Soundness.lean`): `c.WF → c.Enters s → c.InClosure s`. Every state of every configuration some run reaches, microstep by microstep, for any external events and any guards, is in the closure.
- `Chart.runs_inClosure` (`ScxmlCore/Soundness.lean`): for the runs `Chart.runs` computes (the start, then a list of external events each with the guards for its macrostep, under any bound on microsteps), the configuration after each macrostep and every state each microstep enters are in the closure. A configuration within a macrostep is the one before less what a microstep exits, with what it enters, so it lies in the closure too.
- `Chart.mem_closure_iff` (`ScxmlCore/Search.lean`): `c.WF → (s ∈ c.closure ↔ c.InClosure s)`. The validator's worklist search returns exactly the states of the closure.
- `Chart.not_mem_unreachable` (`ScxmlCore/Soundness.lean`): `c.WF → c.Enters s → s ∉ c.unreachable`. The validator never reports a state some run enters.

The proof keeps one invariant through a run: every state of the configuration, and every state the history record holds, is in the closure. The first entry starts from the chart's `initial` list (clause 1). A microstep takes transitions of active states and their ancestors (clause 5), whose targets are in the closure (clause 2); the record holds only states that were active; and each state the entry adds is a target, a restored state, a history state's default (clause 6, with clauses 3, 4 and 5 for the parent's default entry), a default entry (clause 3), a region (clause 4) or an ancestor of one of these (clause 5). The search keeps the invariant that every reached state not waiting in the work list has its successors and its parent reached; each pop lowers the number of states not reached plus the length of the work list by one, so the fuel of one more than the number of states suffices.

`ScxmlCore/AxiomAudit.lean` fails the build when a constant of the model or of the oracle, a theorem or a definition, one no theorem refers to included, depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` shows as the axiom `sorryAx`, so no proof or definition with a gap builds. A `sorry` outside any constant, in an `example`, fails `lake build --wfail` by its warning.

The theorems are about the model. That the crate's interpreter and validator agree with the model is what the oracle test checks, on the charts it generates and the cases it keeps; it is not proved.

## Readings

Where the standard is unclear, or the crate decides a reading, `READINGS.md` gives the text, the reading the model takes and where the crate agrees. It starts with the five places [docs/appendix-d.md](../docs/appendix-d.md) lists where the crate departs from Appendix D's pseudocode, in that order, and names the two departures from the Recommendation the README lists that the model takes as well.

## Fuel

Lean requires every function to end. Where the standard loops without a bound, the model takes fuel:

- the macrostep takes a bound on its microsteps, as the crate does, and stops as a livelock past it;
- the macrostep takes fuel of two more than the bound, which suffices, since each pass of its loop takes a microstep or ends the macrostep; a macrostep that runs out says so (`Run.outOfFuel`);
- the entry procedures take fuel quadratic in the number of states, and an entry that runs out says so (`Entering.outOfFuel`, carried into `Run.outOfFuel`);
- the walks through history defaults and the test for final states take the number of states plus one; `Chart.fuelShort` says, before any run, whether either may run short on a chart;
- the closure's search pops each state once, so the number of states plus one suffices, as `Chart.mem_closure_iff` proves.

The oracle reports each of these, and the oracle test fails on a report, so that a truncated answer is never compared as the model's.
