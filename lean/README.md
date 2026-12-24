# A Lean 4 model of the SCXML interpretation algorithm

This directory holds a definition, in Lean 4, of the core of the algorithm for SCXML interpretation of [Appendix D](https://www.w3.org/TR/2015/REC-scxml-20150901/#AlgorithmforSCXMLInterpretation) of the W3C Recommendation *State Chart XML (SCXML): State Machine Notation for Control Abstraction* (1 September 2015), over the chart as the crate's resolved IR holds it. It lies outside the crate's build: the package excludes this directory, and nothing here is compiled by Cargo.

Every definition is computable, so `#eval` runs a chart, and the examples are checked when the project builds.

## Building

The toolchain is pinned in `lean-toolchain` (Lean 4.37.0). With [elan](https://github.com/leanprover/elan) installed:

```sh
cd lean
lake build
```

The project depends on nothing but Lean's own library. A build that succeeds has checked every proof and every `#guard` in `ScxmlCore/Examples.lean`, run the axiom audit (see "The reachability proof") and built the oracle, `.lake/build/bin/scxml-oracle`. The gate matrix's step `lean-build`, which CI runs, uses `lake build --wfail`. That also fails on any warning the build logs, so a `sorry` anywhere, in an `example` or a `#guard` too, fails it.

## What is modelled

- **The chart** (`ScxmlCore/Chart.lean`): states by position in document order, each with its parent, its children, its kind (atomic, compound, parallel, final, shallow or deep history), its default entry, the transitions it defines and, for a history state, its default; one table of transitions, each with its source, its event descriptors, a guard named by a string, its targets and its type (internal or external). The chart's initial list. Event descriptors match names by prefix of tokens (section 3.12.1).
- **Well-formedness** (`ScxmlCore/WellFormed.lean`): `Chart.WF`, a decidable predicate. The oracle test checks it on every generated chart `resolve` accepts, and no proof covers every chart `resolve` accepts: the oracle refuses a chart that fails it (exit status 3), and the test gives it only charts `resolve` accepted. It checks positions in range, the tree in pre-order, the rules of each kind of state, history defaults whose replacement ends (a written default names a state, and no cycle of defaults can be reached from a history state, under any parent, a cycle whose defaults also name states included), and targets and initial lists that are legal state specifications on their states that are not history states.
- **The tree in pre-order** (`ScxmlCore/Tree.lean`): `Chart.PreOrder`, the subtree of each state, the state and its descendants, as an interval of positions that starts at the state. `Chart.preOrder_iff` proves it equivalent to the rule `Chart.WF` checks of each state: every parent comes before its child, and the state before it is its parent or a descendant of its parent. So every well-formed chart is in pre-order (`Chart.WF.preOrder`). The facts about ancestors there hold of every chart: the proper ancestors of a state fall in position, any two are one an ancestor of the other, and a property that passes from a state to its parent holds of every ancestor.
- **The procedures of Appendix D** (`ScxmlCore/Algorithm.lean`): `getEffectiveTargetStates`, `getTransitionDomain` with `findLCCA`, `computeExitSet`, `addDescendantStatesToEnter`, `addAncestorStatesToEnter`, `computeEntrySet`, `isInFinalState`, `selectEventlessTransitions`, `selectTransitions` and `removeConflictingTransitions`.
- **Runs** (`ScxmlCore/Run.lean`): `exitStates` with the history record, `executeTransitionContent`, `enterStates` with done events, `microstep`, and the macrostep: eventless transitions to quiescence, then the internal events in order. `Chart.start` is the first entry and its macrostep; `Chart.step` one external event and its macrostep. `Chart.Reaches` is the set of configurations and records some run reaches, microstep by microstep, for any events and any guards; `Chart.Enters` the states some run enters.
- **The reachability closure** (`ScxmlCore/Closure.lean`): the six-clause closure the crate's validator computes, as rules (`Chart.InClosure`) and as the validator's search (`Chart.closure`), with the states it reports (`Chart.unreachable`).
- **Legal configurations** (`ScxmlCore/Legal.lean`): `Chart.Legal`, a legal state configuration in the sense of section 3.11, and `Chart.HistorySeparated`, the condition on target lists that name history states under which the proof of "Legal configurations" below holds. It is sufficient for section 3.11's rule and stricter: it also refuses lists that rule allows.
- **The exact condition** (`ScxmlCore/Exact.lean`): `Chart.runGraph`, a search of the pairs of configuration and record the runs reach, and `Chart.runsLegal`, whether each configuration among them is legal; `Chart.runsApart`, whether what each microstep enters is apart.
- **Composition** (`ScxmlCore/Compose.lean`): `Chart.compose` joins charts as the regions of one parallel state, and `Chart.composeNamed` names the parts' states as the crate's `compose` does.
- **A part cut out** (`ScxmlCore/Cut.lean`): `Chart.cut` is one state of a chart with everything below it as a chart of its own.
- **The graph** (`ScxmlCore/Graph.lean`): `Chart.legalGraph` is the search the crate's `configuration_graph` makes, over pairs of configuration and record, with its bound; `Chart.graph` is the same search with the moves the crate refuses taken too.
- **What the crate refuses** (`ScxmlCore/Steps.lean`, `ScxmlCore/Refusal.lean`): `Chart.Accepts` is the check the crate makes of a microstep, that it ends in a legal configuration and takes no row with a target below another one once each history state is replaced.
- **The flat lists** (`ScxmlCore/Flatten.lean`): `Chart.flatten` is the two lists the crate's `flatten` gives, and `Flat.read` the chart they describe.
- **Two charts compared** (`ScxmlCore/Equivalent.lean`): `Chart.equivalent` and `Chart.alike`, what the crate's `is_equivalent` compares, read on resolved charts.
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
- `separated`: whether the chart is `Chart.HistorySeparated`, the condition under which the model's configurations are proved legal ("Legal configurations" below);
- `entries_separated`: whether the chart's entries by default are `Chart.EntrySeparated`, which the theorems of "What the crate refuses" ask;
- `steps`: an object for each step, with the configuration as sorted state ids, the history record (each history state's id with the ids it holds, in document order), the microsteps of the macrostep (the first entry is not counted), whether the run halted or hit the bound, `out_of_fuel`, whether an entry or the macrostep of the step ran out of its fuel, and `accepted`, whether the crate takes the step: the first entry is legal, and each microstep is one `Chart.Accepts`.

A run stops after the step that hits the bound or runs out of fuel. A step that ran out of fuel is not the algorithm's answer, and a caller compares nothing of a run that reports it. The exit status is 0 on success, 1 when an argument or a file cannot be read, 2 when the chart is outside the model or the script is malformed, and 3 when the chart fails `Chart.wf`.

The crate's test `tests/lean_oracle.rs`, ignored by default, runs generated charts, restricted to what the model holds, through the interpreter and through the oracle and compares them step by step, and compares the states `validate_all` reports Unreachable with the oracle's `unreachable`. Half the charts lose one transition in four, so that some states are unreachable and the validator has states to report. Half take history states into their target lists, wherever `resolve` accepts the chart with them, since these are the lists `Chart.HistorySeparated` judges. The test fails when a chart that `resolve` accepts is not `entries_separated`, when a chart that is `separated` has a step that is not `accepted`, and when the interpreter refuses a step as `StepError::IllegalEntry` and the model accepts it, or the other way round. A case where the model reports that its fuel ran short fails:

```sh
(cd lean && lake build)
SCXML_LEAN_ORACLE=lean/.lake/build/bin/scxml-oracle \
    cargo test --features interpret,json --test lean_oracle -- --ignored
```

A second test composes two or three generated charts with the crate's `compose` and asks the oracle, by `scxml-oracle --compose ID COMPOSED (NAME CHART)...`, whether `Chart.composeNamed` gives the same chart, state by state and transition by transition. It then compares a run of the composed chart as the first test does, and fails when every part is `Chart.HistorySeparated` and the composed chart is not. A model that leaves the done events of the parts unrenamed, or that takes the regions in another order, fails it.

A third test asks the oracle, by `scxml-oracle --graph BOUND CHART`, for `Chart.legalGraph` of each generated chart, and compares it with the crate's `configuration_graph`: the nodes and the edges in order, and whether the bound stopped the search. It compares the states the crate's `reachable` answers with `Chart.everActive`, checks that none of them is one `validate_all` reports Unreachable, and then runs the case and looks up each configuration and record a step ends in among the nodes of a complete graph. It fails when a chart that is `Chart.HistorySeparated` has a move the crate refuses, and when a run ends in an illegal entry on a chart that meets `Chart.accepts_of_graph`. The charts of the stored cases come first, whose graphs more often lose a move. It counts the charts that meet the condition only through a row that exits a parent (`Chart.exitPair`). A model that takes two nodes with one configuration and different records for one, that leaves out the edges of transitions without a target, that keeps the moves to illegal configurations or those by a target below another one, that loses an edge, or that answers the first entry's states as the only ones ever active, fails it.

A fourth test gives the oracle, by `scxml-oracle --flatten CHART LISTS [REBUILT]`, the lists the crate's `flatten` makes of each generated chart and the chart it rebuilds from them, and compares them with `Chart.flatten` and `Flat.read`. It runs each case three times: with the chart as drawn, whose lists nearly always drop something, with the chart stripped of what they would drop except the types of its transitions, and with the types made external too. When the chart is `Chart.Lossless`, the interpreter must run the rebuilt chart as it runs the chart. It counts the charts that are not lossless and whose rebuilt chart runs otherwise. A model that leaves out the last row, that calls every chart lossless, that ignores the type of a transition when it decides that, or that reads no first state from the lists, fails it.

A fifth test gives the oracle, by `scxml-oracle --equivalent CHART OTHER`, a generated chart and the same chart with children of its states reordered, and asks whether the two are `Chart.equivalent`, whether they are `Chart.alike`, whether both are `Chart.HistorySeparated`, and whether the entries by default of both are `Chart.EntrySeparated`, as `Chart.alike_steps` asks. It reorders the charts of the stored cases first, whose runs more often end in a refused step, and then draws up to four pairs from each case: one reordered only where `is_equivalent` still answers true, one wherever `resolve` accepts the result, and one where each transition raises an event and only the order of that content tells the charts apart, and one of a chart dense with history states, as the sixth test draws them. It fails when `is_equivalent` answers true for charts that are not `alike`, and when the interpreter runs in two ways, the order of the actions included, charts that `is_equivalent` calls equal or that are `Chart.equivalent` or `Chart.alike`; two runs are the same when they take the same steps and end in the same refusal. It counts the pairs whose lists of targets are in another order, those of them that are not both `Chart.HistorySeparated`, those whose runs end in a refusal, and the pairs that differ and run apart. A model that calls every pair equal, that calls equal charts different when a list is in another order, that ignores the order of the states and transitions, or that leaves the raised events, the initial lists or all but the first target out of `Chart.alike`, fails it, and so does the crate's `is_equivalent` as it was before the three corrections of "Two charts compared" below.

A sixth test draws small charts dense with history states (`tests/common/dense_gen.rs`) and asks the oracle, by `scxml-oracle --runs BOUND CHART...`, for a run `Chart.runGraph` finds whose last microstep the crate does not accept. The interpreter must refuse the last microstep of that run as `StepError::IllegalEntry` and none before it; on a chart where no run has one, it must refuse no step of a drawn run. A chart that is `Chart.HistorySeparated` must have no such run. The same is asked of each generated chart with one row back in that `resolve` refuses, read by the oracle alone, since the condition must hold by itself there too, and `resolve` hides from the other tests nearly every chart a wrong condition would admit. The stored cases are asked first. Half the charts nest a parallel state, a compound state and a state inside it, each with a history state, and where the default of the first leads to one near the source of a row, the row often names it beside another target: the lists `resolve` accepts and a run may refuse. The test fails when fewer than one drawn chart in 200 reaches a target below another one, or fewer than one in 200 an illegal configuration. A condition that drops any one of the eight parts `ScxmlCore/Examples.lean` shows to be needed ("Each part of `Chart.HistorySeparated`", with `singleRegion` and `pinnedDefault`) fails it with the cases and the seed of CI, and so does a search that never lets a guard hold, takes the first selected transition only, forgets what an exit records, or offers no event. A model that accepts every microstep that ends in a legal configuration fails the first and the sixth test on the stored cases, and an interpreter without the check of the replaced targets fails the first, the third and the sixth; the sixth fails with either on the drawn charts alone too.

`SCXML_LEAN_ORACLE_CASES` sets the number of cases (256 by default) and `SCXML_LEAN_ORACLE_SEED` the generator's seed (0 by default).

CI runs all six on every pull request, in the job "Lean model", as two steps of the gate matrix, with 500 cases from seed 0:

```sh
SCXML_LEAN_ORACLE_SEED=0 SCXML_LEAN_ORACLE_CASES=500 \
    scripts/gates/matrix.sh lean.results lean-build lean-oracle
```

The job installs the release `lean-toolchain` names from its archive, checked against the SHA-256 that `scripts/ci/install-lean.sh` pins, and fails unless the six oracle tests ran and passed (`scripts/ci/required-tests-lean.txt`).

### Stored cases

Every case on which the two sides differ is kept. When the test fails, the smallest case it found is written to `tests/lean_oracle/regressions/` as a JSON object:

- `note`: why it is kept; the test writes the difference it found;
- `statechart`: the chart as the crate's model serializes it, which `validate_all` reads;
- `chart`: the chart's IR in the JSON envelope, which the oracle reads and the interpreter runs; it must be the IR `resolve` gives for `statechart`;
- `script`: the script, as the oracle reads it;
- `refused`, for a control of a chart no side may run only: the name of the `ScxmlError` variant `resolve` refuses `statechart` with.

The file is named by a hash of its chart and script. Each run first replays every stored case, in the order of their names, and fails with every one on which the two sides no longer agree, before it draws a new case. A difference that is fixed leaves its case in place, so that it cannot come back. `SCXML_LEAN_ORACLE_REGRESSIONS` names another folder in place of `tests/lean_oracle/regressions/`. The test fails when the folder is missing or holds no stored case, and when the folder in the tree holds fewer than its present cases, so that a lost folder or a moved one cannot pass by replaying nothing.

The folder holds cases the two sides agree on, as controls of what a broken model would get wrong: the smallest charts found on which three broken models differed from the interpreter (a deep history state recording as a shallow one, conflicting transitions all taken, and no done event for a parallel state whose regions are final), the chart of the reading "The domain is taken before the exits", and the chart of the reading "History states are replaced before the entry set is built": two history states whose defaults enter one state in each region of a parallel state, which a model that completes the parallel state after the first replacement enters with two states in one region.

Seven cases are the charts `pinnedDefault`, `keptDefault`, `nestedKept`, `nestedDefault`, `singleRegion`, `besideNamed` and `bothAndGuard` of `ScxmlCore/Examples.lean`, which `resolve` accepts and whose runs end in an illegal entry ("Legal configurations" below). The charts of the first test seldom reach such an entry, so these cases are what catches a `Chart.HistorySeparated` that admits too much: with the condition replaced by one that always holds, the replay fails on all seven. Two more, `aboveAnother` and `aboveRegion "q1" false`, take a row that stands for a state and one below it (the reading "A state above another one"), and both sides refuse it: in the first the microstep would end in a configuration that is not legal, in the second it would not, so only the row shows that it is one to refuse.

It also holds one control of a refused chart: a history state whose written default `<transition>` names no target, targeted while nothing is recorded. The two sides once differed on it: the model found no effective target and changed nothing, and the interpreter entered the history state's parent without a child. Section 3.10.2 does not allow the chart, and the case pins that every side refuses it: `resolve` refuses the chart as `HistoryTransitionWithoutTarget`, `ResolvedChart::from_json` refuses the stored IR, and the oracle refuses that IR as failing `Chart.wf` (exit status 3).

## The reachability proof

On every chart that `Chart.WF` admits, the six-clause closure the validator computes never omits a state some run enters. Four theorems state it:

- `Chart.enters_inClosure` (`ScxmlCore/Soundness.lean`): `c.WF → c.Enters s → c.InClosure s`. Every state of every configuration some run reaches, microstep by microstep, for any external events and any guards, is in the closure.
- `Chart.runs_inClosure` (`ScxmlCore/Soundness.lean`): for the runs `Chart.runs` computes (the start, then a list of external events each with the guards for its macrostep, under any bound on microsteps), the configuration after each macrostep and every state each microstep enters are in the closure. A configuration within a macrostep is the one before less what a microstep exits, with what it enters, so it lies in the closure too.
- `Chart.mem_closure_iff` (`ScxmlCore/Search.lean`): `c.WF → (s ∈ c.closure ↔ c.InClosure s)`. The validator's worklist search returns exactly the states of the closure.
- `Chart.not_mem_unreachable` (`ScxmlCore/Soundness.lean`): `c.WF → c.Enters s → s ∉ c.unreachable`. The validator never reports a state some run enters.

The proof keeps one invariant through a run: every state of the configuration, and every state the history record holds, is in the closure. The first entry starts from the chart's `initial` list (clause 1). A microstep takes transitions of active states and their ancestors (clause 5), whose targets are in the closure (clause 2); the record holds only states that were active; and each state the entry adds is a target, a restored state, a history state's default (clause 6, with clauses 3, 4 and 5 for the parent's default entry), a default entry (clause 3), a region (clause 4) or an ancestor of one of these (clause 5). The search keeps the invariant that every reached state not waiting in the work list has its successors and its parent reached; each pop lowers the number of states not reached plus the length of the work list by one, so the fuel of one more than the number of states suffices.

`ScxmlCore/AxiomAudit.lean` fails the build when a constant of the model or of the oracle, a theorem or a definition, one no theorem refers to included, depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`; a `sorry` shows as the axiom `sorryAx`, so no proof or definition with a gap builds. A `sorry` outside any constant, in an `example`, fails `lake build --wfail` by its warning.

The theorems are about the model. That the crate's interpreter and validator agree with the model is what the oracle test checks, on the charts it generates and the cases it keeps; it is not proved.

## The selection

`ScxmlCore/Selection.lean` proves what `Chart.select`, the model of `selectTransitions` and `selectEventlessTransitions` with `removeConflictingTransitions`, returns:

- `Chart.select_conflictFree`: no two selected transitions have exit sets that meet (`Chart.conflict` is false for every pair), on any chart, configuration and record.
- `Chart.select_spec`: on a chart that `Chart.WF` admits, for a configuration in document order whose states are positions of the chart, the selection is free of conflict, and every enabled transition (`Chart.enabled`: the first transition each atomic state of the configuration, in document order, finds in itself and its ancestors) that no other selected transition preempts is selected. `Chart.Preempts` is the preemption of Appendix D: the exit sets meet, and the source of the one that wins is a proper descendant of the other's, or it comes first in the enabled list and the other's source is not a proper descendant of its own.

The second rests on `Chart.enabled_between`: when a transition of the enabled list comes before a second, and a third after both has its source below the first's, the second's source is below the first's too. The atomic state that enabled the second lies between two states of the first source's subtree, which is an interval (`Chart.PreOrder`). Any walk that reaches the first source takes the first transition, so this atomic state found the second below that source. Without it, a transition dropped for one that a later transition then removes could be left with no selected transition preempting it.

## Legal configurations

`Chart.Legal cfg` is a legal state configuration in the sense of section 3.11: every state of `cfg` is a state of the chart and not a history state, the parent of every state of it is in it, exactly one child of each compound state of it is in it, every child of each parallel state of it is in it, and exactly one top-level state is in it, the one child of the root. `Chart.legal` is the same test as a `Bool` (`Chart.legal_iff`).

`Chart.reaches_legal` (`ScxmlCore/Configuration.lean`): `c.WF → c.HistorySeparated → c.Reaches p → c.Legal p.config`. On a chart that satisfies `Chart.WF` and `Chart.HistorySeparated`, every configuration a run of the model reaches, microstep by microstep, for any events and guards, is legal.

Under `Chart.WF` alone the statement is false. `Chart.WF` checks that targets form a legal state specification only for states that are not history states, so a list may name a history state beside a state that its default or its record conflicts with. `ScxmlCore/Examples.lean` gives counterexamples, in "Legal configurations": well-formed charts some run of which reaches a configuration that is not legal. The chart `besideDefault` enters `B` and the history state `H` first, and `H`'s default enters `A`: the first entry, the first pair `Chart.Reaches` records, leaves the compound state `P` with the two children `A` and `B`. The chart `nestedInside`, which names history states of nested parents, reaches a configuration in which `r2` holds two children. The others are described below.

`Chart.HistorySeparated` is the hypothesis the proof adds. It judges what each target of a list can stand for: a state for itself, a history state for what it recorded, or for its default, followed through the history states the default names (`Chart.Eff`). It asks three things:

- the chart's initial list, and the default of each history state, enter states that are apart (`Chart.Apart`: neither is below the other and their nearest common ancestor is a parallel state) when nothing is recorded (`Chart.blankTargets`);
- every two states of the initial list of a state are a `Chart.initialPair`, and every two targets of a transition a `Chart.rowPair`;
- a transition that may not leave the parent of a history state it targets needs that state's default `Chart.free`: whatever is recorded below the parent, it enters states apart.

A pair is judged with one fact about each history state `a`, of parent `p`: whether `p` is known not to be active when the entry reads the records. That holds for an initial list, which is taken when nothing below its state is active, and for a transition that `Chart.leaves` `p`: no compound state from the source up that is `p` or below it could hold every target, so the domain lies above `p`. A state `z` below `p` cannot hold what `a` stands for when neither a record nor the default of `a` fits below it (`Chart.recordFits`, `Chart.defaultFits`): a record of a shallow `a` never does, and one of a deep `a` does not when `p` forces a state beside `z`, as a parallel state with two regions does. Then no history state below `p` holds a record unless `a` does, and `a` without a record stands for `Chart.blankTargets`. Where `p` may stay active, the same is known only when the default of `a` leads through no history state of another parent (`Chart.settled`). Two states pass (`Chart.separatedPair`) when neither is a history state (`Chart.WF` judges them), or when they are:

- states whose anchors, a history state's parent and any other state itself, are distinct and apart;
- two history states of one parent, of one kind or recording atomic states only (deep, or shallow with children that are all atomic), whose defaults enter states apart (`Chart.twins`): every exit of the parent records both from one configuration;
- a history state `a` of `p` beside a state `b` below `p` that every legal configuration holding `p` holds (`Chart.beside`, `Chart.forced`: each state from `b`'s parent up to `p` is a parallel state or has one child that is not a history state), `a` deep and `b` atomic, or `a` shallow and `b` a child of `p`, where `a`'s default enters `b` or states apart from it. Every record of `a` holds `b`, so what `a` puts in is `b` or apart from it;
- such a history state beside a second history state that can stand only for states like `b` (`Chart.covers`); or
- history states of nested parents (`Chart.nestPair`), with the outer parent `p` not active: a deep history state of `p` and a history state of a state that every legal configuration holding `p` holds, recording atomic states only, with defaults that enter states apart. Their records agree when the entry reads them: both hold nothing, or both come from one configuration (`Chart.Agree`).

Two targets of a transition also pass when the transition exits the parent of a history state whenever it is taken (`Chart.exits`: it `leaves` the parent, and every legal configuration that holds its source holds the parent, `Chart.brings`). That exit writes the record the entry reads, from the configuration the transition was taken in, so the default is never read and the record holds what the source makes certain. `Chart.exitPair` admits such a history state:

- beside a second one, of the same parent and kind, or when both record atomic states only from a configuration that holds the source (`Chart.recordsAtomicFrom`);
- beside a state the source `brings`, atomic when the history state records atomic states only, or a child of the parent of a shallow one.

What the two stand for lies in one legal configuration, and `Legal.apart` says that two states of one, neither below the other, are apart.

The run keeps what the flags need as an invariant (`Chart.NestInv`): the records of the history children of one parent agree, and while `p` is not active, a history state of `p` that holds nothing means that no history state below `p` holds anything, and the records of nested parents agree. Every exit of `p` records all of them from one configuration, and a state below `p` is exited only while `p` is active.

The lists `resolve` admits and the condition once refused are of six kinds. Each is admitted in part, and `ScxmlCore/Examples.lean` runs a chart for each part, and holds a chart `resolve` accepts that reaches a configuration that is not legal for each kind but the first and the fifth:

| Kind of list | Admitted | A counterexample among what is refused |
|---|---|---|
| a shallow and a deep history state of one parent whose children are all atomic | as two history states of one kind are: `shallowAndDeep` | that of the next row |
| two history states of one parent whose defaults name a history state | when the parent is not active, or the defaults lead through its own history states only: `sharedDefault` | `keptDefault` |
| history states of nested parents, named by a default or by a row from inside the outer parent | by a default when nothing is recorded below its parent, by a row that leaves the outer parent: `nestedByDefault`, `nestedFromInside` | `nestedDefault`, `nestedKept` |
| a history state beside a state, its default naming a history state | when the history state's parent is not active, or the default leads through its own history states only: `besideChained` | `pinnedDefault` |
| any of these named by a row that exits the parent whenever it is taken, whatever the defaults name | when the records it writes are apart: `exitedTwins`, `exitedBeside`, `exitedNested`, `exitedChoice` | none; a record that is not apart, `resolve` refuses in every chart measured below |
| a history state of a parallel parent, named from inside the parent | when neither its records nor its default fits below a state the row could stay in: `exitedWhole` | `singleRegion` |

`resolve` refuses the rows of `nested`, `nestedInside`, `keptForSome` and `besideOther`, and so does the condition. In `nestedInside` and `keptForSome` the outer parent stays active while the inner one is exited and entered again, the two records come apart, and the run reaches a configuration that is not legal; `besideOther`, a shallow history state beside a child of a parent that has another child, reaches one too. `nested` does not in the examples: `resolve` reads section 3.11 over every record a history state can hold, and some record makes it illegal.

**What is left of the gap** is one kind of row: a row from inside the parent `p` of a history state it names, below a state that could hold every target, so that `p` may stay active. Whether it does depends on the run: on whether a history state holds a record yet, and which. The condition takes any record as possible there. Some of these lists do reach a configuration that is not legal (the seven charts `pinnedDefault`, `keptDefault`, `nestedKept`, `nestedDefault`, `singleRegion`, `besideNamed` and `bothAndGuard`, where `resolve` leaves the case to the run); others do not in any run, because the default would already have led out of `p`, or because every configuration holds the same states below `p`. No proof says that this is all; it is what these counts show, of charts `resolve` accepts:

| Charts | `Chart.HistorySeparated` | Refused, a run is illegal | Refused, the complete `Chart.graph` is legal |
|---|---|---|---|
| 500 of the oracle test's, seed 0, before the rows that exit | 488 | 1 | 11 |
| the same 500 now | 499 | 1 | 0 |
| 12,000 small charts dense with history states, before | 10,701 | 15 | 1,284 |
| the same 12,000 now | 11,800 | 15 | 185 |

In the 12,000 no initial list, no default and no row from outside the parents it names is refused, and no chart that meets the condition has an illegal node in its graph. For one chart of the last column, `Chart.reaches_legal_of_graph` gives the same conclusion by its graph. The 12,000 were drawn once, by a generator that is not in the repository.

### The exact condition

`Chart.runsLegal` (`ScxmlCore/Exact.lean`) follows which records exist when a row is taken: it searches the pairs of configuration and record that the runs reach, each microstep as `Chart.select` selects it, for each event the chart can tell apart and each set of the guards that matter for it (`Chart.choices`). It refuses a chart only when some run reaches an illegal configuration. Of the 200 dense charts above that `Chart.HistorySeparated` refuses, a run goes wrong in 10; in the other 190 none does, 5 of them charts whose `Chart.graph` holds an illegal node, since that graph takes each active transition alone, whether or not selection would (`shadowed`).

- `Chart.runsLegal_iff`: on a well-formed chart, `Chart.runsLegal` holds exactly when every configuration a run reaches is legal. It does not say that the answer comes in useful time: the pairs can be exponentially many in the size of the chart.
- `Chart.reaches_legal_iff_of_complete`: a search with any bound that ends gives the same answer. It does not say which bound suffices for a chart, or that a search the bound stopped found nothing.
- `Chart.runGraph_sound`: every pair the search holds is one some run reaches, by the microsteps its edges name, so an illegal one is a counterexample, also when the search was stopped. It says nothing of a microstep that ends in a legal configuration, which the crate refuses when a row of it has a target below another one ("What the crate refuses" below).
- `Chart.runGraph_complete`: the search `Chart.runsLegal` makes is never stopped by its bound. It says nothing of a smaller bound.
- `Chart.runGraph_reaches`: when the search ends and every configuration it holds is legal, it holds every pair a run reaches. It says nothing past the first illegal configuration of a run.
- `Chart.exists_illegal`: a chart `Chart.runsLegal` refuses has a run that ends in an illegal configuration. It does not give the run. The oracle's `--runs` gives a run whose last microstep the crate refuses, which may be another one.
- `Chart.exists_choice`: any event and guards select what one of the finitely many choices selects. It is about selection; the name of the event may differ.
- `Chart.HistorySeparated.runsLegal`: what the simple condition admits, the exact one does. The converse does not hold: `nested`, `neverByDefault` and `shadowed`.
- `Chart.runsApart_iff`: on a well-formed chart whose defaults are apart (`Chart.EntrySeparated`, the first two parts of `Chart.HistorySeparated`), `Chart.runsApart` holds exactly when what each microstep of a run enters is apart (`Chart.MeetsApart`). It says nothing of a chart with a default that is not, such as `neverByDefault`, though no run may ever read it.
- `Chart.MeetsApart.reaches_good`: on such a chart every configuration a run reaches is legal. The converse does not hold: `aboveRegion "q1" false` reaches legal configurations only, and one of its rows has a target below another one.

It is exact for `Chart.Reaches`, which takes any event, or none, at any time. The interpreter takes transitions without an event first and the internal events in their order, so it makes fewer runs: no run of the interpreter takes the row that goes wrong in `leftAtOnce`.

**No simple condition is exact.** This is an argument, not a proof in Lean; `ScxmlCore/Examples.lean` runs both constructions on small instances.

- For `Chart.Reaches`, the question is as hard as whether several finite automata accept a common word. `inStep` puts each automaton in a region of a parallel state, moved by one event for each letter. Each state that does not accept has its own row for `check`, which preempts the row of the parallel state, so that row is taken only when every automaton accepts, and it leads into the states of `pinnedDefault`, where a run goes wrong. The chart is no larger than the automata, and uses no guard. That problem is PSPACE-complete (Kozen, "Lower bounds for natural proof systems", 1977), so a condition that takes polynomial time refuses some chart without need or admits one that goes wrong, unless P = PSPACE. A pair of configuration and record is no larger than the square of the chart, so the question is no harder than that either.
- For the interpreter's own runs without a bound on microsteps, no condition at all is exact: its internal queue is a queue of unbounded length, and `QueueMachine.chart` lets a macrostep run any machine that reads a queue, entering the same states when the machine halts. A bound on microsteps makes the question decidable again, by running it.

So `Chart.HistorySeparated` stays a sufficient condition, read off the lists of the chart, and `Chart.runsLegal` is the answer for a chart it refuses.

What the theorem does not cover:

- It is about the model's runs. The oracle test checks that the crate's interpreter agrees with the model, and `tests/codegen_differential.rs` that the generated engine agrees with the interpreter; no proof does.
- The oracle test checks `Chart.WF` on every generated chart `resolve` accepts; no proof shows that every chart `resolve` accepts satisfies it.
- The theorem does not cover a chart that `resolve` accepts and that is not `Chart.HistorySeparated`. `resolve` leaves cases to the run, where some history records make a list illegal. The rustdoc of the check of target lists in `src/resolve/structure.rs` names four: the defaults of the parents nested inside a pinned parent or one the source forces active, a parent the domain keeps only for some records, two parents nested inside a kept parent whose records no pair of the list relates, and a default whose parent stays active while states below the parent leave records, as in `nestedDefault`. Each case is covered when it meets the condition. `pinnedDefault`, `keptDefault`, `nestedKept`, `nestedDefault`, `singleRegion`, `besideNamed` and `bothAndGuard` do not, and their model runs reach a configuration that is not legal. The interpreter refuses that microstep as `StepError::IllegalEntry`, as the stored cases check.

The proof keeps four facts through a run: the configuration is legal, it is in document order, the history record is good (`Chart.RecordGood`: what it restores for a history state lies below the state's parent and is apart, history states of one parent and one kind restore the same states, and each record is the one a legal configuration holding the parent gives), and the records of siblings and of nested parents agree as `Chart.NestInv` says. Then:

- the effective targets of a list the chart writes are states of the chart, apart from each other, and not empty when the list is not (`ScxmlCore/Targets.lean`), since the exits leave nothing active inside a domain (`Chart.NestBelow`); on the way, every call `effTargets` makes on a well-formed chart has fuel left and meets no history state it has replaced already (`Chart.Call`);
- the transitions of a microstep are free of conflict (`Chart.select_conflictFree`) and their domains are active, so the domains are pairwise apart;
- the exit removes what lies inside each domain, and the entry (`Chart.entry_spec`, `ScxmlCore/Entry.lean`) puts back below each domain a legal configuration that holds exactly one child of it. Its fuel suffices, as positions increase down each recursion;
- the domain is taken from the record before the exits (reading "The domain is taken before the exits") and the entry reads the record after them; the records that change belong to exited parents, so the effective targets still lie inside the domain (`Chart.eff_change`).

The theorems behind the wider condition, each with what it says and what it leaves open:

- `Chart.mem_eff_iff`: on a well-formed chart, the model's effective targets are exactly the states the targets stand for (`Chart.Eff`), whatever the record. It says nothing of a chart that is not well-formed, where a cycle of defaults may end the walk early.
- `Chart.blank_of_none`: a history state without a record whose parent is not active, or whose default is `Chart.settled`, stands only for its `Chart.blankTargets`. It does not cover a history state whose parent may be active and whose default leads through another parent's.
- `Chart.nestInv_exits`: the exits of a microstep keep the invariant on the records. It is about the exits only; the entry changes no record.
- `Chart.separatedPair_apart`: two targets that pass `Chart.separatedPair`, with flags that hold, stand for states that are the same or apart. It does not say that a pair that fails it stands for anything illegal.
- `Chart.brings_mem`: a state that a source `Chart.brings` is in every legal configuration that holds the source. It does not say that a state it does not bring is ever missing.
- `Chart.recordsAtomicFrom_spec`: a history state that is `Chart.recordsAtomicFrom` a source records atomic states only from a legal configuration that holds the source and the parent. It says nothing of a record taken while the source was not active.
- `Chart.exitPair_apart`: two targets that are a `Chart.exitPair` stand for states that are the same or apart, when the records of the parents the transition leaves were taken from a legal configuration that holds its source (`Chart.Exited`), as the exits of its own microstep take them. It does not cover a parent that may stay active, nor a pair whose record is older.
- `Chart.fits_of_inside`: when all a history state stands for lies below a state below its parent, `Chart.recordFits` or `Chart.defaultFits` says so. The converse does not hold: a record or a default that fits by these tests may never be one a run holds.
- `Chart.free_apart`: the states a `Chart.free` target stands for are apart, whatever is active. It covers one target, not two.
- `Chart.initial_compat` and `Chart.row_compat`: the effective targets of an initial list, and of a transition, are pairwise apart on a chart that is `Chart.HistorySeparated`. They read records that a run can hold (`Chart.RecordGood`, `Chart.NestBelow`), not any record.
- `Chart.parent_inside_domain`: when a transition `Chart.leaves` the parent of a target, the parent lies inside the domain. The converse does not hold: a parent may lie inside the domain for some records and not for others.

## What the crate refuses

The interpreter and the generated engines refuse a microstep that would end in a configuration that is not legal, and one that takes a row whose targets, each history state replaced by its record or its default, hold a state and one below it. `Chart.Accepts` is that check. Three theorems (`ScxmlCore/Refusal.lean`) say what it comes to:

- `Chart.accepts_iff_rowsApart`: on a chart that is `Chart.WF` and `Chart.EntrySeparated`, from any pair a run of the interpreter reaches, the crate's check passes exactly when the replaced targets of each transition taken can be active together and none lies below another, which is section 3.11's legal state specification. It does not say which of the two faults the crate names when it refuses, and covers no chart whose entries by default are not apart.
- `Chart.runsApart_iff_accepts`: on such a chart `Chart.runsApart` holds exactly when the crate accepts every microstep of every run. It gives no bound on the time the answer takes, and counts runs that take events the interpreter would take later, as `Chart.runsLegal` does.
- `Chart.accepts_of_complete`: a search of the runs with any bound that ends gives the same answer. It says nothing of a search the bound stopped.

Before the check of the targets, the crate completed some of these microsteps and refused others, and `Chart.alike` charts could take different steps in the model. That every chart `resolve` accepts is `Chart.EntrySeparated` is what the oracle test checks on every chart it runs; it is not proved. That the Rust code makes the check `Chart.Accepts` states is checked there too, for the interpreter, and by `tests/codegen_differential.rs` for the generated engine.

## Readings

Where the standard is unclear, or the crate decides a reading, `READINGS.md` gives the text, the reading the model takes and where the crate agrees. It starts with five of the six places [docs/appendix-d.md](../docs/appendix-d.md) lists where the crate departs from Appendix D's pseudocode, in that order, reads the sixth under "Document order", and names the two departures from the Recommendation the README lists that the model takes as well.

## Fuel

Lean requires every function to end. Where the standard loops without a bound, the model takes fuel:

- the macrostep takes a bound on its microsteps, as the crate does, and stops as a livelock past it;
- the macrostep takes fuel of two more than the bound, which suffices, since each pass of its loop takes a microstep or ends the macrostep; a macrostep that runs out says so (`Run.outOfFuel`);
- the entry procedures take fuel quadratic in the number of states, more than they need, and an entry that runs out says so (`Entering.outOfFuel`, carried into `Run.outOfFuel`);
- the walks through history defaults and the test for final states take the number of states plus one; `Chart.fuelShort` says, before any run, whether either may run short on a chart;
- the closure's search pops each state once, so the number of states plus one suffices, as `Chart.mem_closure_iff` proves.

The oracle reports each of these, and the oracle test fails on a report, so that a truncated answer is never compared as the model's.

`ScxmlCore/Fuel.lean` proves that on a chart that `Chart.WF` admits none of them is ever reported, so no answer of the model there is cut short by its fuel. The entry descends from a state to states below it, at greater positions, so its depth is bounded by twice the number of positions left; what a record restores lies below the history state's parent whatever configuration it was taken from, so the bound needs neither legal configurations nor `Chart.HistorySeparated`.

- `Chart.fuelShort_eq_false`: `c.WF → c.fuelShort = false`; the walks through history defaults and the test for final states have fuel enough on every well-formed chart. It does not cover a chart that is not well-formed, which the oracle refuses.
- `Chart.inFinalAux_succ`: where the test for final states is not short of fuel, one more unit gives the same answer. It does not say how much fuel is the least; for the effective targets, `Chart.mem_eff_iff` gives the answer without naming fuel.
- `Chart.entrySet_outOfFuel`: `c.WF → c.RecordBelow r → (c.entrySet r ts).outOfFuel = false`; no entry runs out, for any list of transitions and any record that restores only states below each history state's parent. It does not cover a record that holds other states, which no run makes but a caller could pass.
- `Chart.reaches_recordBelow`: every record a run of a well-formed chart holds is such a record. It says where the recorded states lie, not that they form a legal configuration.
- `Chart.runs_outOfFuel`: `c.WF → ∀ r ∈ c.runs g bound events, r.outOfFuel = false`; no macrostep of any run runs out, for any guards, events and bound on microsteps. A run may still stop at the bound, as a livelock: the theorem does not say that macrosteps end.

## Composition

`Chart.compose id parts` places charts side by side as the crate's `compose` does: one top-level parallel state `id`, with one compound region per part that holds the part's top-level states and enters the part's initial list. The proofs rest on `Chart.Embeds` (`ScxmlCore/Embed.lean`), which says that a chart sits inside another at moved positions, and on `Embeds.Shadow` (`ScxmlCore/Inside.lean`), which says that a configuration and record of the one are what the part sees of a configuration and record of the other. Every theorem below but the first asks that the joined chart and the part be `Chart.WF`; `Chart.compose_local` and `Chart.compose_runs` ask it of every part.

- `Chart.compose_wf` (`ScxmlCore/Compose.lean`): joining one or more well-formed charts whose ids, with the regions' names and `id`, are all different gives a well-formed chart. It does not say that the joined chart is `Chart.HistorySeparated` when the parts are, so `Chart.reaches_legal` is not carried over; the oracle test checks that on generated charts.
- `Chart.compose_local`: no transition of a joined chart leaves its part or enters another. It says nothing of a chart edited after it was joined, as when a transition is added on the parallel state's done event.
- `Chart.compose_first`: the first entry of the joined chart is, inside each part, the part's own first entry. It compares the configuration and the record, not the order in which states of different parts are entered.
- `Embeds.microstep_shadow` (`ScxmlCore/Inside.lean`): while no enabled transition crosses the part's boundary, a microstep of the whole chart is, inside the part, the microstep the part takes with the same event and guards, or nothing when the part selects nothing. It does not say which event the whole chart takes next.
- `Chart.compose_shadow` (`ScxmlCore/Compose.lean`): whatever the joined chart reaches is, inside each part that is `Chart.HistorySeparated`, something the part reaches alone, for any events and guards, shared or not. It does not say with which events: an event the other part raised counts for this one as an event from outside.
- `Chart.compose_runs` (`ScxmlCore/Project.lean`): for the same events, guards and bound, the configuration and record after the start and after each event are, inside a part, those of the part's own run, when the part is `Chart.HistorySeparated` and hears nothing the rest raises (`Chart.HearsNoOther`). It does not cover a run of the joined chart that hits the bound on microsteps, because the parts share that bound, nor the number and order of the microsteps.

`Chart.HearsNoOther` asks that no event descriptor of the part match an event another part raises, a done event of another part included, nor the done events of the regions and of the parallel state. So a part with a transition on `*` never meets it. An external event may be heard by several parts; each takes it as it would alone. The condition can be tested on a given list of parts, and it is about the ids and descriptors after renaming.

### Where the model and the crate's `compose` could differ

A proof about the model does not prove the Rust code. The oracle test compares the two on generated charts. These are the places to look at:

- **Ids.** The crate writes `name.` before each id of a part and refuses a repeated id. The theorems take the ids as given and ask that they be different. `Chart.composeNamed` writes the prefix, and no theorem says that a chart stays well formed under it; the oracle checks `Chart.wf` of the joined chart.
- **Done events.** The crate renames a descriptor `done.state.<id>` that matches a state of the part. A descriptor that matches none stays as written, and may match in the joined chart what nothing raised in the part: in a part named `buyer` without a state of that id, `done.state.buyer` never fires alone, and fires in the joined chart when the region completes. `Chart.HearsNoOther` refuses such a part.
- **Names that are not rewritten.** The crate leaves guard texts, action content and other event names alone. A raised `done.state.<id>` keeps the old name, and an `In()` guard names a state by its old id. In the model a guard is a name and the caller says whether it holds, so the theorems assume that a guard holds in the joined chart exactly when it holds in the part. For `In()` that is not so unless the guard is rewritten.
- **One internal queue.** All parts share it, so a part may hear what another raises. `Chart.compose_runs` excludes this by its condition; the crate does not check for it.
- **Halting.** A part that reaches a top-level final state halts when run alone. Joined, it completes its region, and the joined chart runs on. The two agree on the configuration, because a halted part selects nothing more.
- **What the model leaves out.** Data and extension attributes moved to the region, send and invoke ids, the binding and the data model language, and the errors for each. Shared data can couple parts in ways no theorem here sees.
- **No validation.** The crate returns the joined chart without validating it. `Chart.compose_wf` covers what `Chart.WF` checks, not the rest of what `resolve` and `validate` check.

## Cutting a part out

`Chart.cut J q fid` (`ScxmlCore/Cut.lean`) is the state `q` of the chart `J` with everything below it, as a chart of its own that starts at `q`, and one new top-level final state `fid`. The purpose is to check parts separately and so narrow down where a fault sits. This section says what a tool may claim when it does.

**A transition that leaves the part goes to the new final state; it is not dropped.** A dropped transition would change the part: the selection would let another transition fire that it holds back in the chart, and a state whose only way on leads out would look like a dead end. Sent to the final state, it stays enabled where it was, and the part shows where the chart would leave it. The part then halts. What the chart does after leaving is not in the part.

A transition stays (`Chart.staysIn`) when it has no target, or when one compound state that does not hold `q` holds all its targets and its source, or is its source and the transition is internal. The test reads the chart alone, not the records. So a transition that targets `q` itself counts as leaving, and so does one between two regions of a parallel `q`: both exit `q` and enter it again.

The theorems, for a chart that is `Chart.WF` and a state `q` that is not a history state and not the first state of the chart (`0 < q`), with an id `fid` no state of the chart has:

- `Chart.cut_wf`: if the whole chart is well formed, the part is. It does not say that the part is `Chart.HistorySeparated` when the chart is, and it covers `Chart.WF`, not everything `resolve` and `validate` check. The first state of a chart is left out, because the proof counts on one state before the part.
- `Chart.cut_local`: a transition that `Chart.staysIn` lets pass, of the part or of the rest, never exits or enters a state on the other side of the boundary. It does not say that a transition the test stops does cross: with some records it may not.
- `Chart.cut_shadow`: at every point of a run of the chart, the active states and the records of the part (`Chart.seen`) are a configuration and record of the part's own chart. It does not say that the part's own runs lead there.
- `Chart.cut_drive` and `Chart.cut_runs`: from any point a run of the chart reaches, for as long as no enabled transition crosses the boundary and the chart has not halted (`Chart.KeepsOff`), the same events and guards take the chart and the part through the same states of the part. It covers one microstep after another with the events given; which internal event comes next is for the caller to say, because the chart's queue also holds what other parts raise.
- `Chart.cut_reaches`: if what the part sees when it is entered is its own first entry, then what it goes through until something crosses the boundary is a run it makes alone. An entry at another state, or with records from an earlier stay, is not its own first entry, and then the theorem says nothing.
- `Chart.cut_legal`: if the chart's configuration is legal and `q` is active, what the part sees is legal. The converse fails: a legal part says nothing of the states around it.

### Where the model and the crate's `cut` differ

The theorems are about `Chart.cut`. The crate's `cut::cut` gives another chart in these cases, and the oracle test does not compare the two:

- **A transition that comes back to the cut state.** The crate redirects a list only when it names a state outside `q`. A transition that targets `q` itself, one between two regions of a parallel `q`, and an external one from `q` to a state below it keep their targets, and the part's run goes on where the model's part halts.
- **The final state.** The crate adds it only when a transition leaves; the model always does.
- **The first state of the chart.** The crate cuts it as any other; the theorems leave it out.

The crate says of a run of its part what `Chart.cut_runs` says of the model's, transitions back to `q` included. For those, tests support it and no proof does: a property in `tests/cut.rs` compares runs of a part with runs of the whole chart.

### What a tool may claim

**A fault in the shape of the part is a fault of the chart.** If the part fails `Chart.WF`, the chart does (`Chart.cut_wf` read backwards). No run is needed.

**A fault in a run of the part is a fault of the chart only if the chart can make that run.** Three things have to hold:

1. the chart reaches a point where the part looks as it does at the start of the faulty run;
2. the chart gets the same events, with the same guards holding, in the same order;
3. on the way no enabled transition crosses the boundary, from either side.

Then `Chart.cut_runs` gives the chart the same states, and by `Chart.cut_legal` an illegal configuration of the part is an illegal one of the chart. Without the three, a tool may say "this part can fail when it runs alone", and must not say "this chart fails here". `neverByDefault` in `ScxmlCore/Examples.lean` is the example: the part's default entry is illegal, and the chart never enters the part by default. In `preempted` the part `B` reaches the state `b2`, which the chart never does.

**No fault found in any part does not mean the chart has none.** What the parts do show is this: from a fresh default entry until something crosses the boundary, the chart does nothing inside a part that the part does not do alone. These kinds of fault lie outside that, each with a chart in `ScxmlCore/Examples.lean` that the build runs, whole and part by part:

| Kind of fault | Example | Why no part shows it |
|---|---|---|
| an entry from outside that a part does not survive | `enteredFromOutside` | the transition belongs to the state around the part, and the part alone is only entered by default |
| a fault that needs the record of an earlier stay | `resumed` | the part halts when it is left, so it is never entered a second time with a record |
| a macrostep that never ends because two parts answer each other | `answering` | each part answers once and stops |
| parts that wait for each other | `waiting` | alone, each part is offered the event it waits for as if it came from outside |
| a step that never happens because a transition elsewhere preempts it | `preempted` | the transition that wins is in another part |
| a part that is never entered | `neverEntered` | cutting a part out assumes that it is entered |

The table lists the kinds found, and is not proved complete. A tool that finds no fault in the parts may say "no part fails when it is entered by default and runs alone", and has to check these on the whole chart. The smallest part that holds the source and the targets of the transitions involved, or the regions that raise and hear the events involved, is the smallest place where such a fault can be shown.

## The graph of configurations

`Chart.legalGraph bound` (`ScxmlCore/Graph.lean`) is the graph the crate's `configuration_graph` builds: a node for each pair of configuration and history record the search finds, from the first entry on, and an edge for each transition of an active state, taken alone. The search asks no guard and no event, so it takes every transition that any guards and events could allow. It leaves out a move the interpreter refuses, which is one that would end in a configuration that is not legal or that goes by a row with a target below another one, and finds nothing when the first entry is illegal. `Chart.graph bound` takes those moves too.

**A microstep is not always an edge.** An edge takes one transition, and a microstep may take several: in `twoAtOnce` (`ScxmlCore/Examples.lean`) one event moves two regions, which is a walk of two edges. The true statement is that a microstep is a walk with one edge for each transition it takes. The transitions without a target come first, because another transition of the microstep may exit their source (`leavesFirst`); the others follow in the order the microstep takes them.

**Which charts this holds for:**

| Claim | Charts | Runs |
|---|---|---|
| every microstep is a walk along the edges, and what the search leaves out is never entered | every chart that is `Chart.WF` and whose search ends within the bound | those the interpreter takes: every microstep accepted (`Chart.LegalReaches`) |
| every microstep is one edge | those of the first row without a parallel state; with one, each microstep that takes one transition | the same |
| both, for all runs of the model | those that are `Chart.HistorySeparated` too, or whose `Chart.graph` is complete, holds legal nodes only and has no move the crate refuses | all (`Chart.Reaches`) |
| what the validator reports Unreachable is never entered | every chart that is `Chart.WF`, with no search | all |

The theorems on every well-formed chart (`ScxmlCore/LegalGraph.lean`, the first two in `ScxmlCore/Steps.lean`):

- `Chart.legal_first`: when a microstep ends in a legal configuration, so does its first transition taken alone, which is half of why the interpreter's search loses no part of a microstep the interpreter takes. It says nothing of a microstep that ends in an illegal configuration, and nothing of a target below another one, the other half, which the next theorem has.
- `Chart.microstep_paths`: such a microstep is a path of moves, one for each transition it takes, and when the crate accepts the microstep it accepts each move of the path. The configurations in the middle need not be ones a run reaches.
- `Chart.legalGraph_reaches`: every configuration and record a run of the interpreter reaches is a node of a complete graph. It does not say that a run reaches every node: guards, row priority and eventless transitions can rule one out.
- `Chart.legalGraph_microstep`: every microstep of such a run is a walk along the edges to the node it ends in. It covers one microstep; a run is such walks one after the other, and not every walk is a run.
- `Chart.legalGraph_edge`: a microstep that takes one transition is an edge labelled by it. It does not cover a microstep that takes more, for which an edge may be missing.
- `Chart.select_one`: on a chart without a parallel state every microstep takes one transition, so every microstep is an edge. It does not name the charts with a parallel state that never take two at once.
- `Chart.not_mem_neverActive`: a state no node of a complete graph holds, which is what the crate's `reachable` leaves out, is in no configuration a run of the interpreter reaches. It does not say that a state some node holds is ever entered, and says nothing when the bound stopped the search.
- `Chart.unreachable_neverActive`: a state the validator reports Unreachable is held by no node, complete graph or not. The converse fails: in `pastDefault` the search never finds `A` active and the validator does not report it.
- `Chart.legalGraph_sound`: each edge is a move the crate accepts between its nodes, and each node is legal and at the end of a path of such moves from the first entry. A move is what the chart allows for some guards and events, not what a run makes.
- `Chart.legalReaches_iff`: on a chart that is `Chart.HistorySeparated` the interpreter's runs are all the runs. It gives no way to tell the two apart on another chart.
- `Chart.reaches_legal_of_graph`: when `Chart.graph` is complete and every node of it is legal, every configuration a run reaches is legal and is a node, whatever the target lists name. It proves nothing of a chart whose graph has an illegal node: in `shadowed` only a row that is never selected leads to it. It does not say that the crate accepts every microstep.
- `Chart.accepts_of_graph`: when moreover no move of a node goes by a row with a target below another one, the interpreter accepts every microstep of every run. It does not cover a chart whose graph has such a move, though selection may never take it.

The theorems about `Chart.graph` (`ScxmlCore/Steps.lean`, `ScxmlCore/Graph.lean`). All but the last two ask that the chart be `Chart.WF` and `Chart.HistorySeparated`. `Chart.graph_reaches`, `Chart.graph_microstep` and `Chart.graph_edge` also ask that the graph be complete, that is, that the bound did not stop the search.

- `Chart.microstep_split`: taking the first transition of a microstep alone, and then the others together, ends in the configuration and record the microstep ends in. It covers transitions with a target, and does not compare the events the steps queue or the order of exits and entries. `Chart.microstep_split_of_legal` says the same of any well-formed chart when the first transition alone ends in a legal configuration.
- `Chart.microstep_path`: a microstep from any pair a run reaches is a path of moves, one for each transition it takes, in the order above. The configurations in the middle of the path need not be ones a run reaches.
- `Chart.graph_reaches`: every configuration and record a run reaches is a node. It does not say that a run reaches every node.
- `Chart.graph_microstep`: every microstep from a node a run reaches is a walk along the edges to the node it ends in. It covers one microstep.
- `Chart.graph_edge`: a microstep that takes one transition is an edge labelled by it. It does not cover a microstep that takes more.
- `Chart.graph_legal`: every node is a legal configuration, those no run reaches included, whether or not the graph is complete. It does not say that a run reaches the node.
- `Chart.graph_sound`: on any chart, each edge is a move between its nodes, and each node is at the end of a path of moves from the first entry. It says nothing of whether the moves end in legal configurations.
- `Chart.graph_bound`: on any chart, a graph that is not complete holds as many nodes as the bound allows, so nothing but the bound stops the search. It does not say which bound is enough for a chart.

A proof about the model does not prove the Rust code; the oracle test compares the crate's graph, and the states its `reachable` answers, with `Chart.legalGraph` and `Chart.everActive`. The model has no quorums, delays, data or invocations, which the crate's search leaves free as it does guards.

## Two charts that differ only in where their states stand

`Chart.Renames c d φ τ` (`ScxmlCore/Renames.lean`) says that the chart `d` is the chart `c` with its states moved by `φ` and its transitions by `τ`, where the regions of a parallel state keep their order, and so do two history states of one parent whose defaults both raise events. The next two sections use it.

- `Chart.Renames.runs`: such charts make the same runs, macrostep by macrostep, for the same guards, bound and events: the same configuration, record, count of microsteps, halt and livelock, and in each microstep the same transitions, exits and entries in the same order, but for the positions. It asks that `c` be `Chart.WF` and that `φ` and `τ` keep the order inside every configuration a run reaches (`Chart.KeepsOrder`: of its states, and of their transitions that raise events), and says nothing of two charts that write one behaviour in two ways.
- `Chart.Renames.steps`: on every `Chart.WF` chart, the first entries of such charts agree, and so does each microstep from a legal configuration: both sides select the same transitions, end in a legal configuration or not together, and go on alike when they do. It says nothing of a step from a configuration that is not legal.

## Two charts compared

The crate's `is_equivalent` matches the states of two charts by id and compares what each holds. `Chart.equivalent c d` (`ScxmlCore/Equivalent.lean`) is that comparison on resolved charts: matched states hold the same, the transitions of a state stand in the same order, and the order of the document is the same where it can decide something, that is, between states that can be active together, between history states of one parent whose defaults both raise events, and between transitions that raise events and can be taken together. `Chart.alike` leaves out the order of the lists that name states as well: `resolve` puts each in document order, so a history state that moves past a state named beside it moves in the list too.

**`is_equivalent` answered true for charts that behave differently, in three cases.** Each has a pair of charts in `ScxmlCore/Examples.lean` whose runs come apart. `src/diff.rs` now reports the difference in all three, and `tests/diff_runs.rs` holds them:

| Difference it missed | Counterexample | How the runs differ |
|---|---|---|
| the first child, where a history state without a default stands for it | `firstChild` | the chart starts in another state |
| a child moved across a transition of its parent while another moved the other way, so that as many children stand before the transition | `acrossTransition` | the events the two transitions raise come in the other order |
| the order of two history states whose defaults run content | `defaultsInOrder` | the events the defaults raise come in the other order |

- `Chart.equivalent_runs`: two charts that are `Chart.equivalent` make the same runs, the same states in the same order after each macrostep, for the same guards, bound and events, when the first is `Chart.WF` and every configuration it reaches is legal. It does not cover a chart with a run into an illegal configuration.
- `Chart.equivalent_steps`: on every chart that is `Chart.WF`, two charts that are `Chart.equivalent` agree on the first entry and on each microstep from a legal configuration, and one ends in an illegal configuration exactly when the other does. It says nothing of what follows an illegal configuration, where the crate refuses the microstep, and it does not say that the crate refuses a microstep for a target below another one in both, which `Chart.alike_steps` does.
- `Chart.Relisted.runs` (`ScxmlCore/Relisted.lean`): on a chart that is `Chart.WF` and `Chart.HistorySeparated`, the order in which a list of targets, an initial list or a history default names its states changes no run. It does not cover a chart that is not `Chart.HistorySeparated`.
- `Chart.Relisted.runs_of_apart`: the same on a chart that is `Chart.WF` and `Chart.EntrySeparated` when what each microstep of a run enters is apart (`Chart.MeetsApart`), which follows the records a run leaves. It does not cover a chart with a run that enters a state above another one, where the order does decide in the model (below).
- `Chart.alike_runs`: two charts that are `Chart.alike`, both `Chart.WF` and `Chart.HistorySeparated`, make the same runs. It does not say that charts which are not alike run differently, and it does not cover charts that are not `Chart.HistorySeparated`.
- `Chart.alike_runs_of_apart`: two charts that are `Chart.alike` and `Chart.WF` make the same runs when every configuration the first reaches is legal and the second is `Chart.EntrySeparated` and `Chart.MeetsApart`. It does not cover a pair where the second fails that, and there the statement is false.

**Without a condition on the lists it is false.** In `aboveRegion` (`ScxmlCore/Examples.lean`) a row names two history states, one that stands for the parallel state `W` and one that stands for a state in the region `Q` of `W`. With `W` first the model enters `Q` by default and then the state the record holds; with the record first `Q` holds a state already and takes no default entry. The two charts differ only in the place of the history state among its siblings, so they are `Chart.alike` and `is_equivalent` calls them equal:

- with another child of `Q` recorded (`aboveRegion "q2"`), one chart reaches an illegal configuration and the other does not;
- with the default child recorded (`aboveRegion "q1"`), both reach legal configurations only, and one runs the content of `Q`'s default entry, whose event moves another region.

So that every configuration is legal is not enough, which `Chart.equivalent_runs` asks where the lists agree in order. This is a counterexample for the algorithm, which refuses nothing. The crate refuses the row in all four charts, and with that refusal no condition on the lists is left:

- `Chart.alike_steps` (`ScxmlCore/Refusal.lean`): two charts that are `Chart.alike`, `Chart.WF` and `Chart.EntrySeparated` have the same first entry, and from two runs that agree both select the same transitions, the crate refuses the microstep in both or in neither, and the runs agree after a microstep it takes, in the states, the records, the queue and the order of exits and entries. It covers one microstep from pairs that carry the facts a run keeps (`Chart.Kept`), which `Chart.LegalReaches.kept` gives of every pair a run of the interpreter reaches, and says nothing of what follows a refused microstep.
- `Chart.alike_reaches`: such charts reach the same configurations and records by the runs of the interpreter, by the ids of the states. It gives no bound on how many microsteps each takes, which `Chart.alike_steps` does one by one.
- `Chart.Relisted.microstepCore_of_rows`: on a chart that is `Chart.WF` and `Chart.EntrySeparated`, a microstep whose rows are apart is the same whatever the order of the lists, from any pair a run of the interpreter reaches. It does not cover a microstep the crate refuses, or a chart with an entry by default that is not apart.

None of these covers what the model leaves out: data, executable content other than `<raise>`, invocations, delays and quorums, which `is_equivalent` compares too. That `is_equivalent` answers true only for charts that are `Chart.alike` is what the oracle test checks on generated charts; it is not proved.

## The flat lists

`Chart.flatten` (`ScxmlCore/Flatten.lean`) is what the crate's `flatten` returns: one row for each state, with its id, kind, parent, depth and whether the chart enters it first, and one for each transition and target, with source, target, event and guard. The crate's function takes every chart and returns lists for display, not a chart. `Flat.read` is the chart the lists describe if they are taken at their word: each row is an external transition with one target, all rows of a history state are its default, a compound state enters its first child that is not a history state, and nothing raises an event.

**For all the charts `flatten` accepts, the claim that the flat chart takes the same steps is false.** It holds for the charts that are `Chart.Lossless`. Each thing the lists drop has a chart in `ScxmlCore/Examples.lean` whose chart read back makes another run:

| Dropped | Counterexample | What the chart read back does |
|---|---|---|
| which rows are one transition with several targets | `twoTargets` | takes the first row alone, and enters the other region by default |
| that a transition of a compound state is internal | `staysInside` | leaves the parallel state around it and enters the other region again |
| a transition without a target | `holdsBack` | takes the transition of the parent it held back |
| the `initial` of a compound state | `namesInitial` | enters the first child |
| an event a state, an `<initial>`, a transition or a history default raises | `raisesOnEntry`, `raisesOnTransition` | never takes the transition on that event |

- `Chart.flatten_renames`: on a chart that is `Chart.WF` and `Chart.Lossless`, the chart read back is the chart, its transitions in the order of the rows. It does not say that a chart that is not lossless reads back as another, nor that the chart read back is `Chart.WF`.
- `Chart.flatten_runs`: on such a chart, the chart read back takes the same steps for the same guards, bound and events. It does not cover the rest of what `flatten` drops and the model does not have: data, executable content other than `<raise>`, invocations, delays and quorums.

`Chart.Lossless` is sufficient, not necessary: an event raised that no transition hears is dropped without changing a run. A transition of a state that is not compound may be internal, since the type decides nothing there. A transition written after a child of its state is listed before that child's transitions; that changes the order of the table, which only orders raised events, so a lossless chart runs the same. `flatten` copies an event and a guard as written, where `resolve` trims them and puts the descriptors in one order.

The oracle test compares the crate's lists with the model's on generated charts, and runs lossless charts and the charts rebuilt from their lists with the interpreter. A proof about the model does not prove the Rust code.
