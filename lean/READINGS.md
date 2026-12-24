# Readings of the standard in the Lean model

The model follows the algorithm of Appendix D of the W3C Recommendation *State Chart XML (SCXML): State Machine Notation for Control Abstraction* (1 September 2015). Appendix D is informative; where it and the normative text disagree, or where neither says what happens, the model decides a reading. Each reading below gives the text, the reading the model takes, where the model takes it, and where the crate takes the same reading. Paths are relative to the repository root; line numbers are those of the tree at the last commit that changed this file.

The first five are the crate's own departures from the pseudocode, in the order and under the names `docs/appendix-d.md` gives them, which explains each at length. "Document order" reads the sixth, "The content of a microstep's transitions runs in document order". The README lists all six under "Where the crate differs from Appendix D's pseudocode". Two others read departures from the Recommendation itself that the README lists under "Departures from the Recommendation": "A history state without a default transition" reads its fifth, "A history state may write no transition", and "The bound on microsteps" its first, "A step is bounded". The rest read text that leaves a case open.

## History entry stays below the domain

**The text.** The prose of `computeEntrySet`: "Then add any ancestors that will be entered within the domain of the transition. (Ancestors outside of the domain of the transition will not have been exited.)" The history arm of `addDescendantStatesToEnter` walks the restored or default states up to the history state's parent: `addAncestorStatesToEnter(s, state.parent, ...)`.

**The reading.** A microstep enters only proper descendants of its transition's domain. Every ancestor walk stops at the domain, the history arm's walk to the parent included, so a transition into a history state from inside its parent, whose domain lies below that parent, enters nothing above the domain. The pseudocode as written would enter states that were never exited and could give a region two active children.

Once the history states of a list are replaced before the entry set is built (the fifth reading), this one follows from it: the walk up from the states that replace a history state ends at the domain.

**The model.** `Chart.ancestorsWithin` (lean/ScxmlCore/Algorithm.lean), used by `Chart.addAnc`.

**The crate.** docs/appendix-d.md:69; src/interpret/machine.rs:2961 (`walk`, which ends at the domain); tests/common/oracle.rs:802 (`compute_entry_set`).

## Each history state's default content runs

**The text.** Appendix D stores the default content in a map keyed by the history state's parent, `defaultHistoryContent[state.parent.id] = state.transition.content`, so a second history state of the same parent overwrites the first. Section 3.10.2: the processor "MUST behave as if the transition had taken the default stored state configuration for that history state as its target" and "MUST execute any executable content in the transition after the parent state's onentry handlers".

**The reading.** Each history state whose default the entry takes runs its default's content, after its parent's `onentry`, in document order of the history states. A default whose parent the microstep does not enter runs nothing.

**The model.** `Chart.effDefaults` (lean/ScxmlCore/Algorithm.lean), which gives the history states whose default the entry takes, `Entering.historyContent` and `Chart.enterStates` (lean/ScxmlCore/Run.lean).

**The crate.** docs/appendix-d.md:118; src/interpret/machine.rs:2506.

## Completion walks up through parallel states

**The text.** Appendix D's `enterStates`, on entering a final state, queues `done.state` of its parent and looks one level further: `if isParallelState(grandparent): if getChildStates(grandparent).every(isInFinalState): ...`. Section 3.1.3: "When all of the children reach final states, the parallel element itself is considered to be in a final state".

**The reading.** After the parent's done event, walk up while the ancestor is a parallel state whose children are all in final states, queueing `done.state.<id>` of each, innermost first, and stop at the first that is not. A parallel state completes whichever region finishes last, a region that is itself a parallel state included.

**The model.** `Chart.doneWalk` (lean/ScxmlCore/Algorithm.lean), called by `Chart.enterStates`.

**The crate.** docs/appendix-d.md:151; src/interpret/machine.rs:2518.

## The domain is taken before the exits

**The text.** `exitStates` calls `computeExitSet`, which takes each transition's domain from the history record before the exits. `enterStates` runs after the exits and calls `computeEntrySet`, which calls `getTransitionDomain` again, with the record the exits updated.

**The reading.** The domain of each transition is taken once, from the record before the exits, and the entry uses it; the states that replace a history state are those of the record after the exits. This departs from the pseudocode, whose second domain can differ from the first, and then leaves an illegal configuration.

Take a parallel state `P` of one region `R`, with a deep history state `H` of `P` whose default targets `R`; `R` enters `A`, which holds `A1` and `B`, and `A1` has a transition on `go` to `H`. Before the exits `H` records nothing and stands for `R`, so the domain of `go` is the root: `A` and `R` do not hold `R` as a proper descendant, and `P` is not a compound state. Every active state is exited, and `H` records `A1`. With that record the pseudocode's second domain is `A`: the entry adds `A1`, then from the history arm its ancestors `A` and `R` up to `H`'s parent `P`, and from the domain `A` nothing more, so `P` is not entered and `R` is active without its parent. With the domain taken before the exits, the entry adds the ancestors up to the root, `P` among them, and the configuration is `P`, `R`, `A`, `A1` again.

**The model.** `Chart.microstepCore` (lean/ScxmlCore/Run.lean); the chart above is `oneRegion` in lean/ScxmlCore/Examples.lean, which checks both domains and the configuration.

**The crate.** docs/appendix-d.md:199; src/interpret/machine.rs:1973 (the domain kept at selection) and :2357; src/interpret/domain.rs:113.

## History states are replaced before the entry set is built

**The text.** Section 3.10.2: the processor "MUST behave as if the transition had taken the stored state configuration for that history state as its target", or the default one. Section 3.13: "The effective target state(s) of the transition is the state or set of states specified by its 'target' attribute, with any history states being replaced by the corresponding stored state configuration or default stored state configuration." Appendix D's `computeEntrySet` calls `addDescendantStatesToEnter` on the targets as written, and its history arm walks the states that replace each history state up to the parent, completing the parent's parallel states, before the next target is visited; the compound arm does the same for a compound state's initial list.

**The reading.** Every history state of a list is replaced first, by its record or its default, a history state a default names in turn; the effective targets are descended into, then their ancestors are added up to the domain. A compound state entered by default replaces its initial list the same way, as a whole. Take a compound state `P` whose one child is the parallel state `a` of the regions `r1` (`x1`, `x2`) and `r2` (`y1`, `y2`), and deep history states `h1` and `h2` of `P` defaulting to `x2` and `y2`. The list `h1 h2` enters `P`, `a`, `r1`, `x2`, `r2`, `y2` in either order; the pseudocode completes `a` with `y1` after `h1` and then adds `y2`.

**The model.** `Chart.entrySet` and the compound case of `Chart.addDesc`, which descend `Chart.effTargets`; `addDesc` has no history arm (lean/ScxmlCore/Algorithm.lean). The chart above is `soleChild` in lean/ScxmlCore/Examples.lean, beside `twoRegions`, `besideRegion`, `nested` and `nestedInside`.

**The crate.** docs/appendix-d.md, item 5; src/interpret/machine.rs (`Entering::stored`, `by_default_entry`); src/interpret/domain.rs (`substitute`); src/codegen/engine.rs (`Enter::stored`); tests/common/oracle.rs (`compute_entry_set`, `substituted`). `resolve` refuses a list that some records make, so replaced, no legal state specification (src/resolve/structure.rs, `illegal_set`); `nestedInside` shows the case of a row from inside a parent that it refuses, which the model runs.

## A state above another one

**The text.** Section 3.11 allows no state of a legal state specification to be an ancestor of another, and section 3.10.2 asks that what replaces a history state be one. It does not say what a processor does when only the run shows that the replaced list is none.

**The reading.** The list is illegal, and the crate refuses the microstep that takes it, wherever the microstep would end (`Chart.Accepts`). In the chart `aboveAnother`, `e` stands for `Q` by the default of `h` and for `q2` by the record of `hq`, and is refused. The algorithm itself refuses nothing: `Chart.microstepCore` enters each effective target as `addDescendantStatesToEnter` does, a compound one with its default entry, whether or not another effective target lies below it. In `aboveAnother` that gives `Q` its default child `q1` beside `q2`, a configuration that is not legal. When the lower target is what the default entry enters, the configuration is the one a single entry gives, and the content of the default entry runs. For a region of a parallel state the order of the targets would decide: once the region holds a state it takes no default entry.

**The model.** `Chart.nests` (lean/ScxmlCore/Algorithm.lean); `Chart.Accepts` and `Chart.legalMoves` (lean/ScxmlCore/Steps.lean); `aboveAnother` and `aboveRegion` (lean/ScxmlCore/Examples.lean). `Chart.accepts_iff_rowsApart` (lean/ScxmlCore/Refusal.lean) says, of a chart that is well-formed and `Chart.EntrySeparated`, that the two things the crate refuses, a configuration that is not legal and a target below another one, are together the lists that are no legal state specification.

**The crate.** `Run::check_entry` with `Run::target_below` (src/interpret/machine.rs) and `check_entry` of a generated module (src/codegen/engine.rs) refuse the microstep as `StepError::IllegalEntry`. `resolve` refuses a list that is so whatever the run does, and accepts one that is so for some records only among the cases it leaves to the run; a chart that is `Chart.HistorySeparated` has none (`Chart.row_compat`). The transcription of the pseudocode in tests/common/oracle.rs enters what the algorithm enters.

## A history state without a default transition

**The text.** Section 3.10.2 requires a `<history>` element to hold one `<transition>`, the default history configuration: its `<transition>` "Occurs once". It gives no meaning to a history state that holds none.

**The reading.** A history state that writes no transition takes its parent's default entry, with no content: a compound parent's default entry, or, when that names a history state, the parent's first child that is not a history state; every region of a parallel parent. A `<transition>` that names no target is not this case: `resolve` refuses it, and `Chart.WF` does not hold for it.

**The model.** `Chart.parentsDefault` and `Chart.historyDefault` (lean/ScxmlCore/Algorithm.lean); `Chart.kindOk`, the case of a history state (lean/ScxmlCore/WellFormed.lean).

**The crate.** The README, "Departures from the Recommendation", item 5; src/resolve/entry_exit.rs:524 and :535 (`parents_default`, `default_of_parent`); src/resolve/mod.rs:365 (the doc of `ResolvedState::history_default`); src/resolve/structure.rs:2032 (`HistoryTransitionWithoutTarget`).

## An empty initial list

**The text.** Section 3.2.1, `initial` of `<scxml>`, and section 3.3, `<state>`: when no initial state is specified, the first child state in document order is the default initial state.

**The reading.** An empty `initial` list is no list: the chart enters its first top-level state, and a compound state its first child that is not a history state. The resolved chart stores the result, so the model reads `State.initial` and `Chart.initial` as given.

**The model.** `State.initial` (lean/ScxmlCore/Chart.lean); `build` (lean/ScxmlCore/Build.lean) lowers a chart so.

**The crate.** src/resolve/mod.rs:802 and :817 (`default_entry`, `chart_default_entry`).

## Document order

**The text.** Appendix D sorts each set it walks: `atomicStates = configuration.toList().filter(isAtomicState).sort(documentOrder)`, each state's transitions `s.transition.sort(documentOrder)`, `statesToExit.toList().sort(exitOrder)` and `statesToEnter.toList().sort(entryOrder)`. Ties are not possible within one list. Section 3.13, which is normative, fixes the order of the content of several transitions in one microstep: "It MUST then execute the executable content contained in the transitions in document order." Appendix D, which is informative, runs it in the order the transitions were selected: `executeTransitionContent` walks `enabledTransitions`, which `selectTransitions` fills in the document order of the atomic states that selected them.

**The reading.** Positions are document order (a depth-first pre-order walk), for the states and for the transition table alike: a state's transitions stand in the table in the order written, each at its place among the state's children. Selection visits the active atomic states in document order and each tries its own transitions, then each ancestor's, in the order written; a transition several atomic states select is taken once, at its first place. The transitions of a microstep keep that order for the conflict test and the entry. Their content runs in document order, the order of their positions, as section 3.13 says. The two orders can differ only when a state's transition is taken with a transition of a state below it, in another region of a parallel state. The outer one comes first in document order when it is written before the child that holds the inner one, and first in selection order when the first atomic state to select it comes before the atomic state that selects the inner one. The orders differ when these two disagree. Section 3.13 then runs first the content of the transition written first, and Appendix D that of the transition selected first. Exits run in reverse document order, entries in document order. Targets and initial lists are sets in document order.

**The model.** `Chart.enabled` and `Chart.firstEnabled` (lean/ScxmlCore/Algorithm.lean); `Chart.exitStates`, `Chart.documentOrder`, `Chart.executeTransitionContent`, `Chart.enterStates` and `Chart.microstepCore` (lean/ScxmlCore/Run.lean); the examples `contentOrder` and `contentOrderMirror` (lean/ScxmlCore/Examples.lean).

**The crate.** src/interpret/mod.rs:44 (Semantics, steps 1 and 3); src/resolve/mod.rs:26 (Canonical ordering); src/interpret/machine.rs:2329 (the content in document order); src/codegen/engine.rs:2977 (the same in the generated engine).

## Conflict removal order

**The text.** Appendix D's `removeConflictingTransitions` takes the enabled transitions in order; for each it scans the transitions kept so far: when their exit sets meet, `if isDescendant(t1.source, t2.source)` the kept one is removed, else the new one is preempted and the scan stops.

**The reading.** As written: the earlier transition in selection order wins, unless the later one's source is a descendant of the earlier one's, in which case the later one replaces every kept one it conflicts with. The crate tests nesting of the domains in place of meeting exit sets; on a legal configuration the two tests agree, since each exit set holds the active state the transition was selected from.

**The model.** `Chart.preempts` and `Chart.removeConflicting` (lean/ScxmlCore/Algorithm.lean).

**The crate.** src/interpret/machine.rs:2129 (`remove_conflicting`) and :1012 (the rule stated on `Machine::step`).

## Final states in parallel states

**The text.** Section 3.4 lists the children of `<parallel>`: `<onentry>`, `<onexit>`, `<transition>`, `<state>`, `<parallel>`, `<history>`, `<datamodel>` and `<invoke>`. `<final>` is not among them, yet `isInFinalState` and `enterStates` are written for any parent.

**The reading.** A final state is never the child of a parallel state; a chart with one is not well formed. A region completes only by a final child of its own.

**The model.** `Chart.kindOk`, the case of a final state (lean/ScxmlCore/WellFormed.lean).

**The crate.** src/resolve/structure.rs:1895 (`FinalInParallel`).

## Done events

**The text.** Appendix D's `enterStates`: entering a final state whose parent is the `<scxml>` element sets `running = false`; otherwise it queues `done.state.<parent id>` with the final state's done data, and checks the grandparent as above.

**The reading.** Entering a top-level final state halts the run and queues no event. Entering any other final state queues `done.state.<parent id>`, then the walk of "Completion walks up through parallel states". Done data is not modelled. The events go to the internal queue after the entering state's `onentry` and content, in the order the states are entered, and the states after it in the same microstep are still entered.

**The model.** `Chart.enterStates` (lean/ScxmlCore/Run.lean), `Chart.doneEvent`.

**The crate.** src/interpret/machine.rs:2516; tests/common/oracle.rs, `enter_states`.

## A halted configuration and the empty configuration

**The text.** `mainEventLoop` runs `while running`; `exitInterpreter` then exits every active state, `configuration.delete(s)` for each, so the configuration ends empty. The text gives no meaning to an event sent after that, nor to a configuration with no state.

**The reading.** A run that enters a top-level final state halts: its configuration keeps every state active at that point, the final state included, and is reported as halted. A step from a halted configuration takes no event and changes nothing. The `onexit` content `exitInterpreter` runs is not modelled, since the internal queue it could fill is never read again. The configuration is never empty: the chart's initial list is not empty, and a microstep enters below every domain it exits. A step from the empty configuration, which no run reaches, selects nothing and returns it unchanged; the crate refuses it before stepping.

**The model.** `Chart.halted`, `Chart.step`, `Run.halted` (lean/ScxmlCore/Run.lean).

**The crate.** src/interpret/mod.rs:120 (Halting); src/interpret/machine.rs:1767 (`exit_if_halted`); src/interpret/check.rs:78 (an empty configuration refused).

## An empty record

**The text.** `addDescendantStatesToEnter` and `getEffectiveTargetStates` test `if historyValue[state.id]`, which an empty record may or may not satisfy.

**The reading.** A history state whose record holds no state counts as one with no record: it takes its default.

**The model.** `Record.restores` (lean/ScxmlCore/Algorithm.lean).

**The crate.** src/interpret/domain.rs:79 and src/codegen/engine.rs:1204 (`substitute` in each engine); tests/common/oracle.rs, `effective_target_states`.

## Each history state is substituted once

**The text.** `getEffectiveTargetStates` recurses through each default's targets with no bound. A default that names another history state is not forbidden, so two defaults may name each other.

**The reading.** Within one computation of the effective targets each history state is replaced once; a second meeting adds nothing. On a chart without a cycle of defaults this changes no result, since a second replacement would add the same states. A history state from which a cycle of defaults can be reached is replaced without end: section 3.13 replaces each history state by its default, which names a history state again, so the default is no "valid state specification" (section 3.10.2), whatever other states it names. `resolve` refuses it as `HistoryDefaultCycle`, and `Chart.WF` does not hold for it (`Chart.noDefaultCycle`). The guard stays for a chart the model is given unchecked.

**The model.** The `seen` list of `Chart.effTargetsAux` and `Chart.effDefaultsAux` (lean/ScxmlCore/Algorithm.lean); `Chart.noDefaultCycle` (lean/ScxmlCore/WellFormed.lean); `cycle` and `openCycle` in lean/ScxmlCore/Examples.lean.

**The crate.** src/interpret/domain.rs (`substitute`); src/codegen/engine.rs (`substitute`); src/resolve/structure.rs (`histories_reaching_a_cycle`, refused as `HistoryDefaultCycle`).

## The initial transition

**The text.** `interpret` calls `enterStates([doc.initial.transition])`. The source of that transition is the `<scxml>` element, which has no proper ancestor for `findLCCA` to return.

**The reading.** The chart's initial transition has the root as its domain, and its entry counts as no microstep.

**The model.** `Chart.firstEntry` (lean/ScxmlCore/Run.lean).

**The crate.** src/interpret/machine.rs:2280 (`first_entry`); tests/common/oracle.rs, `domain_over`.

## Internal transitions

**The text.** `getTransitionDomain`: `if t.type == "internal" and isCompoundState(t.source) and tstates.every(lambda s: isDescendant(s,t.source))`, the domain is the source; else the LCCA of the source and the targets.

**The reading.** As written: an internal transition from an atomic or a parallel state, or to a state outside its source, behaves as an external one.

**The model.** `Chart.domain` (lean/ScxmlCore/Algorithm.lean).

**The crate.** src/resolve/entry_exit.rs:632.

## Event descriptors

**The text.** Section 3.12.1: an event descriptor matches an event name "if its string of tokens is an exact match or a prefix of the set of tokens in the event's name"; `*` matches every name, and a trailing `.*` or `.` matches as the descriptor without it.

**The reading.** A descriptor is `*` or a name. A name matches itself and every name that continues it after a `.`. A transition with no descriptor is eventless and takes no event; one with descriptors is never eventless.

**The model.** `Descriptor.matches` (lean/ScxmlCore/Chart.lean), `Chart.takes` (lean/ScxmlCore/Algorithm.lean).

**The crate.** src/resolve/events.rs:105.

## Guards

**The text.** A guard is a boolean expression of the data model (section 5.9), evaluated each time `conditionMatch` asks.

**The reading.** A guard is a name, and the caller lists the names that hold for a whole macrostep. A transition with no guard holds.

**The model.** `Guards` and `Chart.holds` (lean/ScxmlCore/Algorithm.lean).

**The crate.** src/interpret/mod.rs:11 (guards are the caller's); tests/semantics_properties.rs:22 (the test's guard answers, fixed for each step).

## The bound on microsteps

**The text.** The macrostep loops until no eventless transition is enabled and the internal queue is empty, with no bound.

**The reading.** A macrostep takes at most a bound of microsteps, counted from the start of the step, the external event's included. The microstep past the bound is not taken, and the run stops as a livelock.

**The model.** `Chart.microstep` and `Chart.macrostep` (lean/ScxmlCore/Run.lean).

**The crate.** The README, "Departures from the Recommendation", item 1; src/interpret/machine.rs:1789 (`tick`); src/interpret/mod.rs:115.

## Internal events that enable nothing

**The text.** The macrostep dequeues an internal event and selects transitions for it; when it selects none the loop takes the next.

**The reading.** As written: eventless transitions are tried first, then the internal events in the order queued, each that enables nothing dropped. The queue is empty at the end of a macrostep that did not halt or stop.

**The model.** `Chart.nextInternal` and `Chart.macrostepAux` (lean/ScxmlCore/Run.lean).

**The crate.** src/interpret/machine.rs:2599 (`advance`).
