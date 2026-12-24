# Where the crate differs from Appendix D's informative pseudocode

Appendix D of the W3C Recommendation *State Chart XML (SCXML): State Machine Notation for Control Abstraction* (1 September 2015, https://www.w3.org/TR/2015/REC-scxml-20150901/) gives the interpretation algorithm as pseudocode. Appendix D is informative. In six places its pseudocode and the normative text disagree, and the crate follows the normative text. The interpreter and the generated engine behave alike in all six.

1. [History entry stays below the domain](#history-entry-stays-below-the-domain)
2. [Each history state's default content runs](#each-history-states-default-content-runs)
3. [Completion walks up through parallel states](#completion-walks-up-through-parallel-states)
4. [The domain is taken before the exits](#the-domain-is-taken-before-the-exits)
5. [History states are replaced before the entry set is built](#history-states-are-replaced-before-the-entry-set-is-built)
6. [The content of a microstep's transitions runs in document order](#the-content-of-a-microsteps-transitions-runs-in-document-order)

## History entry stays below the domain

### The case

A transition whose target is a history state and whose domain lies below that history state's parent. This happens when the transition's source lies inside the parent and the states the history state enters (its recorded value, or the targets of its default transition when nothing is recorded) lie inside the same smaller subtree. The example below uses the default transition; a recorded value takes the same path through the second loop of the history arm.

### The chart

```xml
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0">
  <state id="s0"><transition event="go" target="a1"/></state>
  <state id="P">
    <transition event="quit" target="end"/>
    <history id="h" type="deep"><transition target="b1"/></history>
    <parallel id="Q">
      <state id="R1" initial="a2">
        <state id="a1"/>
        <state id="a2"/>
      </state>
      <state id="R2">
        <state id="b1"><transition event="again" target="h"/><transition event="next" target="b2"/></state>
        <state id="b2"/>
      </state>
    </parallel>
  </state>
  <final id="end"/>
</scxml>
```

After `go` the configuration is `P, Q, R1, a1, R2, b1`. Nothing has left `P`, so `h` has no recorded value. Then the external event `again` arrives; its transition goes from `b1` to `h`.

### What the pseudocode does

1. `getTransitionDomain` takes the effective targets, the targets of `h`'s default transition: `b1`. The domain is the least common compound ancestor of the source `b1` and `b1`, which is `R2`.
2. `computeExitSet` therefore exits only `b1`.
3. `computeEntrySet` calls `addDescendantStatesToEnter(h)`. With no recorded value it takes the default branch:

   ```text
   for s in state.transition.target:
       addDescendantStatesToEnter(s, ...)
   for s in state.transition.target:
       addAncestorStatesToEnter(s, state.parent, ...)
   ```

   The second loop walks from `b1` up to `h`'s parent `P`, not up to the domain `R2`. It adds `R2` and `Q`. Because `Q` is parallel, `addAncestorStatesToEnter` also adds every region of `Q` with no state in the set yet: `R1`, and through its default, `a2`.
4. `enterStates` enters every state of the set, in document order: `Q`, `R1`, `a2`, `R2`, `b1`.

`Q`, `R1` and `R2` were never exited, so their `<onentry>` runs a second time without an `<onexit>` in between. `a1` was never exited either, so the configuration becomes `P, Q, R1, a1, a2, R2, b1`: the region `R1` has two active children, which no legal configuration allows.

### What the prose says

The description of `computeEntrySet`, directly above the pseudocode, says:

> Then add any ancestors that will be entered within the domain of the transition. (Ancestors outside of the domain of the transition will not have been exited.)

Only states below the domain are entered. In the example that is `b1` alone, and the configuration after `again` is `P, Q, R1, a1, R2, b1`, the same as before, with `b1` exited and entered once.

### The reading this crate implements

A microstep enters only proper descendants of its transition's domain, the subtree the same microstep exited. In the history arm of the entry procedure, the ancestor walk from the restored or default states stops at the domain when the domain lies below the history state's parent.

The reading keeps three properties that the rest of the Recommendation relies on. The pseudocode's result breaks each of them in the case above:

- every configuration is legal (one active child per compound state, every region of an active parallel state active);
- a state's `<onentry>` runs only after its `<onexit>` or on its first entry;
- the exit set and the entry set describe the same subtree.

None of the three is proved for the crate. For the first, the Lean model proves that its own runs reach only legal configurations on a chart that is well-formed (`Chart.WF`) and whose target lists meet a condition on history states stricter than section 3.11 (`Chart.HistorySeparated`; `Chart.reaches_legal`, [lean/README.md](../lean/README.md#legal-configurations)). Tests, not proofs, check that every chart `resolve` accepts is well-formed in this sense. In each of the four cases `resolve` admits and leaves to the run, some history records make the list give a configuration that is not legal ([item 5](#history-states-are-replaced-before-the-entry-set-is-built)). The interpreter and the generated engine check the configuration each microstep's entry leaves and the replaced targets of each transition it takes, and refuse an illegal configuration, or a target below another one, as `StepError::IllegalEntry` before the microstep enters anything. On a chart that passes the full tier of `ResolvedChart::check`, no step returns an illegal configuration.

Where the transition's domain is the history state's parent or one of its ancestors, the walk up to the parent stays inside the domain and both readings enter the same states. Charts that do not meet the case above behave exactly as the pseudocode says.

Once the history states of a list are replaced before the entry set is built ([item 5](#history-states-are-replaced-before-the-entry-set-is-built)), this reading follows from it: the walk up from the states that replace a history state is `addAncestorStatesToEnter(s, domain)`, which never leaves the domain.

### How it is checked

- The interpreter and the generated engine implement this reading, and the test suite pins the chart above and the smaller ones derived from it.
- The test suite carries an independent transcription of Appendix D that is compared with the interpreter over generated charts. It follows the pseudocode line by line except at the six points this page lists, where it states the crate's reading and names the lines it departs from.
- The reachability check uses the same reading, so a state counted reachable is one a run can enter.
- A test counts the states a history row below the domain enters: none between the domain and the history state's parent.

### The other reading

An implementation that follows the pseudocode as written is faithful to the text, and on charts without this case both readings agree. Where they differ, the pseudocode's result is a configuration the rest of the Recommendation calls illegal, which is why this crate takes the prose.

## Each history state's default content runs

### The case

A state with two history states, neither with a recorded value, and a transition that targets both, as in `target="h1 h2"`. Each history state takes its default transition.

Every exit of the state records both history states, so they hold records of one exit or none. `validate` and `resolve` admit the list only when, for every records the history states can hold, the list with each history state replaced by its record or its default is a legal state specification (section 3.11): with no record, the two defaults together; with records, a shallow and a deep history state are refused together when a child of the state that is not atomic can be recorded, since the shallow one restores that child beside the states below it that the deep one restores. A history state from which a cycle of defaults can be reached is refused as `HistoryDefaultCycle`: replacing it by its default never ends, so the default is no "valid state specification" (section 3.10.2).

### What the pseudocode does

`addDescendantStatesToEnter` stores the default transition's content in a map keyed by the history state's parent:

```text
defaultHistoryContent[state.parent.id] = state.transition.content
```

The second history state of the same parent overwrites the first. `enterStates` then runs one content per parent, the last one written.

### What the normative text says

Section 3.10.2: if the parent has not been visited, the processor "MUST behave as if the transition had taken the default stored state configuration for that history state as its target", and "MUST execute any executable content in the transition after the parent state's onentry handlers". Each history state's default transition is taken, so each one's content runs.

### The reading this crate implements

The crate keeps the default content of each history state and runs every one of them after the parent's `onentry`, in document order of the history states. The map is an artifact of the pseudocode, not a rule. The order is the one section 3.13 gives the content of several transitions taken together: "in document order". It holds whatever order the defaults are taken in: when the default of `h1` names `h2`, an earlier history state of the same parent, entering `h1` takes `h1`'s default and then `h2`'s, and `h2`'s content still runs first.

### How it is checked

A test in each engine enters two history states of one parent through their defaults, with the targets written in either order, and expects both contents to run in document order. Another enters a history state whose default names an earlier history state of the same parent, and expects the earlier one's content first. The generated charts draw such defaults, and the independent transcription of Appendix D runs the contents of one parent in document order of the history states.

## Completion walks up through parallel states

### The case

A parallel state whose last region to finish is itself a parallel state. For example, `P` has the regions `A` and `B`, and `B` is a parallel state with the regions `B1` and `B2`. `A` reaches its final state first; then `B2` reaches its final state after `B1`.

### What the pseudocode does

When `enterStates` enters a final state, it raises `done.state` for the final state's parent and checks one level further:

```text
parent = s.parent
grandparent = parent.parent
internalQueue.enqueue(new Event("done.state." + parent.id, s.donedata))
if isParallelState(grandparent):
    if getChildStates(grandparent).every(isInFinalState):
        internalQueue.enqueue(new Event("done.state." + grandparent.id))
```

Entering `B2`'s final state raises `done.state.B2` and, since every region of `B` is final, `done.state.B`. `P` is not checked, so `done.state.P` is never raised, though every region of `P` is in a final state. Had `B` finished before `A`, entering `A`'s final state would have raised `done.state.P`. Completion depends on the order in which the regions finish.

### What the normative text says

Section 3.1.3: "When all of the children reach final states, the parallel element itself is considered to be in a final state". A parallel region that has completed is in a final state, so `P` is.

### The reading this crate implements

After a final state's parent raises its `done.state`, the crate walks up while the ancestor is a parallel state whose children are all in final states, and raises `done.state.<id>` for each, innermost first, once each. In the example, entering `B2`'s final state raises `done.state.B2`, `done.state.B` and `done.state.P`. Every event the pseudocode raises is still raised, in the same order.

### How it is checked

Tests in each engine finish the regions in each order and expect the outer parallel state to complete once; others complete a parallel state whose regions all finish in one microstep, and a parallel state of one region whose region is a parallel state.

## The domain is taken before the exits

### The case

A transition from inside the one region of a parallel state into that parallel state's deep history state, when the history state has no recorded value and its default transition targets the region. A history state that writes no default takes its parent's default entry in this crate, which for a parallel state is its regions, so it meets the case too.

### The chart

```xml
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">
  <parallel id="P">
    <history id="H" type="deep"><transition target="R"/></history>
    <state id="R" initial="A">
      <state id="A" initial="A1">
        <state id="A1"><transition event="next" target="A2"/></state>
        <state id="A2"><transition event="go" target="H"/></state>
      </state>
    </state>
  </parallel>
</scxml>
```

After `next` the configuration is `P, R, A, A2`, and `H` has no recorded value. Then `go` arrives; its transition goes from `A2` to `H`.

### What the pseudocode does

`microstep` calls `exitStates`, then `enterStates`, and each calls `getTransitionDomain` for the transition: `computeExitSet` before the exits and `computeEntrySet` after them.

1. In `computeExitSet`, `getEffectiveTargetStates` takes the targets of `H`'s default transition, `R`. `findLCCA` of `A2` and `R` passes `A` and `R`, which do not hold `R` as a proper descendant, and `P`, which is not compound, so the domain is the `<scxml>` root. The exit set is `A2, A, R, P`.
2. `exitStates` records `H` before any exit: the atomic descendants of `P` in the configuration, `A2`. Then it exits `A2`, `A`, `R` and `P`.
3. In `computeEntrySet`, `getEffectiveTargetStates` now finds the recorded value `A2`, and `findLCCA` of `A2` and `A2` gives `A`.
4. `addDescendantStatesToEnter(H)` adds `A2` and walks up to `H`'s parent: `A` and `R`. `addAncestorStatesToEnter(A2, A)` adds nothing.
5. `enterStates` enters `R`, `A` and `A2`.

`P` was exited and is not entered again: the configuration becomes `R, A, A2`, which holds a region without its parallel parent and no child of `<scxml>`. `P`'s `<onexit>` ran and its `<onentry>` does not.

### What the normative text says

Section 3.13 defines the exit set and the entry set of a transition "in configuration C", the configuration the transition is taken in, and the processor "MUST first exit all the states in the transitions' exit set" and then "enter the states in the transitions' entry set". `getTransitionDomain`'s own description names one state for both sets: "all states that are exited or entered as a result of taking 'transition' are descendants of it". Section 3.11 requires a legal configuration to contain every `<state>` and `<parallel>` ancestor of an atomic state it contains.

### The reading this crate implements

A transition has one domain, taken when it is selected, from the recorded values as they stand before the microstep's exits. The microstep exits below that domain and enters below it. A history state is still replaced by the value `exitStates` recorded, as the pseudocode does. In the example, `go` exits `A2, A, R, P`, records `A2`, and enters `P, R, A, A2`: the configuration is the same as before, with `P`'s `<onexit>` and `<onentry>` run once each.

The two calls give different domains only on this case. A recorded value changes only when the microstep exits the history state's parent, so the calls differ only when the first domain lies above that parent and the second below it, which needs the source and every other target inside the parent. A compound parent then holds the source and every effective target, so the first domain lies at or below it and the parent is not exited. A parallel parent's deep record holds an atomic state of every region, and its shallow record every region, so with two regions or more `findLCCA` again passes the parent. With one region, a shallow record holds the region itself, which again puts the domain above the parent; a deep record lies inside the region, and with the source inside the region the domain falls below the parent. With a value recorded before the transition, the first domain already lies inside the region, and the parent is not exited.

### How it is checked

- An interpreter test takes this chart's transition before and after `H` holds a value and checks the exits, the entries, the record and the configuration; a test in each engine takes it on a chart with the source as the region's initial state.
- The transcription of Appendix D in the test suite takes the domain from the recorded values before the exits, names the call it departs from, and is compared with the interpreter on this chart and on generated charts, which draw parallel states of one region with history states beside the region.

## History states are replaced before the entry set is built

### The case

A transition, an `initial` attribute or an `<initial>` transition whose list names a history state together with another state whose entry completes a parallel state above the history state's value. The simplest form is two history states of one parent whose defaults enter two regions of a parallel state.

### The chart

```xml
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="o">
  <state id="o"><transition event="go" target="h1 h2"/></state>
  <state id="P">
    <history id="h1" type="deep"><transition target="x2"/></history>
    <history id="h2" type="deep"><transition target="y2"/></history>
    <parallel id="a">
      <state id="r1" initial="x1"><state id="x1"/><state id="x2"/></state>
      <state id="r2" initial="y1"><state id="y1"/><state id="y2"/></state>
    </parallel>
  </state>
</scxml>
```

Nothing has left `P`, so neither history state has a recorded value. `go` names both.

### What the pseudocode does

`computeEntrySet` calls `addDescendantStatesToEnter` on `t.target` as written, one target after the other. For `h1` the history arm takes the default `x2`, then calls `addAncestorStatesToEnter(x2, P)`, which adds `r1` and `a` and, `a` being parallel, every region of `a` with no state in the set yet: `r2`, and through its default, `y1`. Only then is `h2` visited: its default adds `y2`. The set is `P, a, r1, x2, r2, y1, y2`: the region `r2` has two active children. With `target="h2 h1"` the pseudocode instead adds `x1` beside `x2`, so its result also depends on the order the list is written in. The compound arm does the same for a compound state's `initial` list.

### What the normative text says

Section 3.10.2: the processor "MUST behave as if the transition had taken the stored state configuration for that history state as its target", or "the default stored state configuration". Section 3.13: "The effective target state(s) of the transition is the state or set of states specified by its 'target' attribute, with any history states being replaced by the corresponding stored state configuration or default stored state configuration", and the complete target set adds their ancestors, the other regions of each parallel state among them, and the default initial states of each compound state with no child among them.

### The reading this crate implements

Every history state of a list is replaced first, by its record or its default, and a history state a default names is replaced in turn; then the entry set is built from the effective targets as section 3.13 builds it. In the example the effective targets are `x2` and `y2`, and `go` enters `P, a, r1, x2, r2, y2` in either written order. A compound state entered by default replaces the history states of its `initial` list in the same way, as a whole. The default content of each history state replaced by its default runs as [item 2](#each-history-states-default-content-runs) says.

`validate` and `resolve` refuse a list only when some records the history states can hold make the replaced list no legal state specification (section 3.11), and they refuse every such list that is an initial list or a row that pins no parent and whose source forces no parent of the list active. They judge a default as read when no history state below its parent holds a record, and refuse every default that is illegal then. On an admitted list of those kinds no effective target is an ancestor of another, and the pseudocode's `statesForDefaultEntry` agrees with section 3.13's default initial states. The rule admits four cases where some records make the list illegal and leaves them to the run: the defaults of the parents nested inside a parent the row pins or its source forces active, a parent the domain keeps only for some records, two parents nested inside a kept parent whose records no pair of the list relates, and a default read while its parent stays active and states below the parent have left records, as in `nestedDefault`. In the chart `pinnedDefault` of [lean/ScxmlCore/Examples.lean](../lean/ScxmlCore/Examples.lean), `resolve` accepts the row `w` of `q1`, which names `q1` and the deep history state `h1` of the parallel state `P` above it. On the first entry `h1` holds nothing, its default names the history state `hq` of `Q`, and `hq`'s default names `q2`, so the microstep would give `Q` the two children `q1` and `q2`. Both engines refuse that microstep as `StepError::IllegalEntry` ([item 1](#history-entry-stays-below-the-domain)). In the chart `aboveAnother` there, the replaced list holds a state and a state below it, which section 3.11 allows in no legal state specification, and both engines refuse the microstep too, whatever configuration it would end in. The pseudocode would go on: whether the upper state takes its default entry then depends on the order of the list (`aboveRegion` there). With the refusal, the engines take a microstep exactly when the replaced list of each of its transitions is a legal state specification, and the order of a list decides nothing; the Lean model proves both of itself, on charts that are well-formed and whose entries by default are apart (`Chart.accepts_iff_rowsApart`, `Chart.alike_steps`), as every chart the oracle test drew was. A default from which a cycle of defaults can be reached is refused, not read: its replacement never ends, so it is no "valid state specification" (section 3.10.2), and `getEffectiveTargetStates` recurses through it without a base case.

### How it is checked

- Tests in each engine enter this chart and the chart whose defaults enter one region each beside a third state, in either written order and either order of declaration, from a row, from an `initial` attribute and from an `<initial>` transition; this chart from the chart's initial list; and a history state beside a region of a parallel state below its parent.
- The transcription of Appendix D in the test suite replaces the history states of a list before it descends, names the lines it departs from, and is compared with the interpreter on generated charts.
- The validator's rule is held to an enumeration of every record state, on a family of charts with history states of one parent and of nested parents, named from outside and from inside.

## The content of a microstep's transitions runs in document order

### The case

A state's transition is taken in one microstep with a transition of a state below it. That needs two active atomic states below the outer state, so a parallel state at or below it, and two transitions that do not conflict. At least one of them is targetless, since a targetless transition exits nothing. The two orders differ when one transition comes first in document order and the other first in selection order. Either the outer transition is written before the child that holds the inner one but selected by an atomic state after the inner one's, as below, or it is written after that child but selected by an atomic state before the inner one's, as in the mirror chart further down.

### The chart

```xml
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">
  <parallel id="P">
    <transition event="go"><log label="P"/></transition>
    <state id="a">
      <state id="a1">
        <transition event="go"><log label="a"/></transition>
      </state>
    </state>
    <state id="b">
      <state id="b1"/>
    </state>
  </parallel>
</scxml>
```

On `go`, `a1` selects its own transition. Neither `b1` nor `b` has one, so `b1` selects `P`'s. `P`'s is targetless and exits nothing, so the two do not conflict and both are taken.

### What the pseudocode does

`selectTransitions` visits the atomic states in document order and fills `enabledTransitions` in that order: `a1`'s transition, then `P`'s. `executeTransitionContent` runs the content of each in the list's order:

```text
procedure executeTransitionContent(enabledTransitions):
    for t in enabledTransitions:
        executeContent(t)
```

So `a` is logged, then `P`.

### What the normative text says

Section 3.13: "To execute a set of transitions, the SCXML Processor MUST first exit all the states in the transitions' exit set in exit order. It MUST then execute the executable content contained in the transitions in document order. It MUST then enter the states in the transitions' entry set in entry order." `P`'s transition is written before `a1`'s, so `P` is logged, then `a`.

### The reading this crate implements

The content of a microstep's transitions runs in document order. The resolved chart holds its transitions in document order: each state's in the order written, placed among its children where the document places them (`Transition::children_before`, which the XML reader sets). So the order of the rows is the order of the content. Selection, conflict removal, the exits and the entry keep the pseudocode's selection order, and a microstep lists its transitions in that order. When `P`'s transition is written after `b`, the two orders agree and `a` is logged first.

The orders also differ in the mirror case, where the outer transition is written after the region and selected first:

```xml
<parallel id="P">
  <state id="a">
    <state id="a1"/>
  </state>
  <state id="b">
    <state id="b1">
      <transition event="go"><log label="b"/></transition>
    </state>
  </state>
  <transition event="go"><log label="P"/></transition>
</parallel>
```

On `go`, neither `a1` nor `a` has a transition, so `a1` selects `P`'s, and `b1` selects its own. The pseudocode logs `P`, then `b`. `b1`'s transition is written first, so the crate logs `b`, then `P`.

The same sentence of section 3.13 orders the default content of several history states of one parent ([item 2](#each-history-states-default-content-runs)).

### How it is checked

- A test in each engine takes `go` in this chart and expects `P`'s content first. With `P`'s transition after `b` it expects `a1`'s first, and in the mirror chart `b1`'s first.
- Another test takes `P`'s transition with a target beside `a1`'s targetless one, and expects the exits, then `P`'s content, then `a1`'s.
- The Lean model runs the raises of a microstep's transitions in the order of their positions. Its examples `contentOrder` and `contentOrderMirror` check this chart and the mirror chart.
