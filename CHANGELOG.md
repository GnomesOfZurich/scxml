# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.5.1] - 2026-12-26

### Breaking

- None.

### Added

- The VS Code extension comes with `scxml-lsp` built in, in packages for Linux, macOS and Windows ([editors/vscode/README.md](editors/vscode/README.md)).
- `validate_all_within` is `validate_all` under the limits of an `InputLimits`.

### Fixed

- The npm `chart.validate()` stops at `maxHistorySteps`, as `chart.check()` does.

## [0.5.0] - 2026-12-25

### Breaking

- `Span` gains `end`, the position one past the last byte; add it to struct literals ([migration](MIGRATION.md#source-positions)).
- `SpanTable::span_of` returns the range of the text at fault, such as the id in a `target`; for the start tag, use `SpanTable::state` or `SpanTable::transition` ([migration](MIGRATION.md#source-positions)).
- Error texts of `validate_report_for_input` end with the line and column of the text at fault ([migration](MIGRATION.md#source-positions)).
- `parse_xml_with` under limits refuses a state id over 256 bytes, as `sanitize::check` already did; shorten the id ([migration](MIGRATION.md#state-ids-under-limits)).
- The XML reader refuses a `<foreach>` without `array` or `item` and a `<cancel>` with neither `sendid` nor `sendidexpr` as `MissingAttribute`, where it read an empty text; write the attribute ([migration](MIGRATION.md#required-attributes)).
- `validate`, `resolve` and the untrusted readers refuse a list of two history states that can give a state two active children, where one lies below the other's parent and a default of the list leads through a third history state between them; the run already refused the step. Change one of the targets ([migration](MIGRATION.md#history-states-in-one-list)).
- The interpreter and generated modules refuse a microstep by a target list that, with each history state replaced by its record or its default, holds a state and one below it, as `StepError::IllegalEntry`; 0.4.0 completed one that ended in a legal configuration. In the list, keep only the target that stands for the deeper state ([migration](MIGRATION.md#a-target-below-another-one)).
- A generated module's `ConfigError` gains `TargetBelow { state, below }`; add an arm to an exhaustive `match`, and generate the module again, in shared mode the engine and all its chart modules together ([migration](MIGRATION.md#a-target-below-another-one)).
- The untrusted readers, `sanitize::check`, `sanitize::check_draft`, `validate_report_for_input` under limits and `ResolvedChart::from_json` stop with `Limit::HistorySteps`, a new variant, at a chart whose lists take more than 1,000,000 steps through the defaults of history states; validation without limits refuses nothing for it, and its time still grows with the square of such a chart, or faster. Raise `max_history_steps` of `InputLimits` or `ResolveLimits`, or `maxHistorySteps` in the npm package, for such a chart ([migration](MIGRATION.md#steps-through-history-defaults)).
- `to_xstate` refuses a target that names no state and a history state without a default beside an initial that is one, where it wrote a machine no reader takes back; repair the chart first ([migration](MIGRATION.md#export-to-xstate)).

### Added

- `scxml-lsp`, a language server: diagnostics, outline, go to definition, find references, rename, hover and completion ([lsp/README.md](lsp/README.md)).
- A VS Code extension that highlights `.scxml` files, shows an icon for them in light and dark themes and runs `scxml-lsp` ([editors/vscode/README.md](editors/vscode/README.md)).
- `diagnose` returns every error and warning of an XML document with its range, and reads on after a refusal.
- `cut::cut` takes a state and everything below it out as a chart of its own, and lists what crossed the cut.
- `cut::narrow` returns the smallest part of a chart that has a given validation error.
- `parse_xml_located` returns a refusal of the XML reader with its range.
- `Position`, `Span::start` and `Span::range`.
- `SpanTable` places warnings, state ids, references to them and event descriptors, `SpanTable::state_element` gives a state's whole element, and `SpanTable::state_at` gives the innermost state around a byte.
- [docs/conformance.md](docs/conformance.md) gives each normative statement of sections 3 to 6 of the Recommendation with its status, code and tests.
- `IsoDuration::parse_css_time` reads a CSS2 time, the standard form of the `delay` of a `<send>`.
- `Micro::skip`, in the interpreter and in generated modules, drops the event queued for an action the caller did not run, so that a failed element ends its block as section 4.9 of the Recommendation requires.
- `Micro::raise_before`, in the interpreter and in generated modules, reports an event raised between two actions, such as an error in a `<donedata>`, which is taken before `done.state`.

### Fixed

- The chart JSON readers, the untrusted one included, refuse half of a surrogate pair before a character outside ASCII, such as `"\uD800é"`, where they panicked.
- `flatten`, `compose` and code generation no longer take time that grows with the square of a long list.
- `diff` and `is_equivalent` report the order of a state's children in three more places where it changes what the chart does; two such charts compared equal.
- `diff` reports a transition that moved across a child of its state also when the state gains or loses another transition, where it named only the one added or removed.
- `validate` and the untrusted readers accept a CSS2 time such as `1s` as the `delay` of a `<send>`, as section 6.2.2 of the Recommendation gives it, beside `PT1S`.
- A comment that holds `--` is refused with the line and column of the `--`, also when single hyphens stand before it.
- In a document that starts with a byte order mark, the content of `<data>`, `<assign>` and `<content>` is no longer three bytes off, and positions count the mark.
- `UnexpectedAttribute` and `Warning::SkippedAttribute` name the state by its id as read, where they gave the source text with its references.
- The XState readers refuse a reserved action without `params` as `MissingKey` of `params` at the action, where they named a key inside an object the input does not have.
- A start tag with many foreign attributes is read in linear time.
- README lists five more departures from the Recommendation.

### Changed

- The XML reader refuses a start tag that is not well-formed before it reads what the tag says: `<scxml p:q="1" x/>` is refused for `x`, not for the prefix `p`.
- The Lean model covers `compose`, a part cut out of a chart, the state graph, `flatten` and `is_equivalent`, and admits more lists of history states; `lean/README.md` states what each theorem means and leaves out.
- Lean model: on charts that are well-formed and `Chart.EntrySeparated`, the engines' check of a microstep, as the model states it, passes exactly when what each of its transitions enters is a legal state specification (`Chart.accepts_iff_rowsApart`), and two charts that differ only in an order `is_equivalent` ignores take the same steps and refuse the same ones, whatever their history states (`Chart.alike_steps`).
- Lean model: two charts that differ only in an order `is_equivalent` ignores also make the same runs when their runs enter no state above another one (`Chart.alike_runs_of_apart`); `lean/README.md` has a counterexample without such a condition.
- Lean model: `Chart.runsLegal`, which holds exactly when every configuration a run reaches is legal (`Chart.runsLegal_iff`), and in `lean/README.md` the argument that no condition simple to decide is exact. An oracle test runs the illegal entries the model finds through the interpreter.
- The crate is passively maintained after this release: later releases bring security and bug fixes.

## [0.4.0] - 2026-12-21

### Breaking

- `parse_xml`, `parse_xml_with` and `parse_untrusted` refuse an id or id reference that is not an NCName, such as `2`, `-a` or `a:b`, as `ScxmlError::UnsafeIdentifier`; rename the id and every reference to it ([migration](MIGRATION.md#ids)).
- `validate`, `validate_all`, `validate_report`, `StatechartBuilder::try_build` and `sanitize::check` refuse a state or data id, or a non-empty send id, invoke id or `sendid` value, that is not an NCName, as `ScxmlError::UnsafeIdentifier`; rename the id ([migration](MIGRATION.md#ids)).
- `to_xml` and `write_xml` refuse an id, id reference, or non-empty send id, invoke id or `sendid` that is not an NCName, such as `2` in a chart read from JSON or XState; rename the id before writing ([migration](MIGRATION.md#ids)).
- `resolve`, `resolve_with` and the structural pass of `validate` refuse a state id that holds XML white space, as `UnsafeIdentifier` of `Field::StateId`; rename the state ([migration](MIGRATION.md#ids)).
- The XML reader trims white space around the `id` of `<send>` and `<invoke>` and the `sendid` of `<cancel>`; compare with the trimmed text ([migration](MIGRATION.md#ids)).
- `Transition` and `ArchivedTransition` gain `children_before`, the number of the state's children written before the transition; add `children_before: 0` to struct literals and archive charts again ([migration](MIGRATION.md#transition-order-and-fingerprints)).
- The interpreter and the generated engine run a microstep's transition content in document order (section 3.13), not selection order; where a state's transition is taken with one of a state below it, place the outer transition before or after the child that holds the inner one to pick the order ([migration](MIGRATION.md#transition-order-and-fingerprints)).
- The resolved transition table follows document order, with each state's transitions among its children; where a chart writes a transition after a child state, its `TransitionId`s, generated `Transition` variants, span table rows and state graph edges change; re-key data stored by row or edge ([migration](MIGRATION.md#transition-order-and-fingerprints)).
- `FINGERPRINT_VERSION` is 2, so every fingerprint changes and interpreter snapshots, generated-module snapshots and IR JSON envelopes of version 1 are refused; resolve the chart again, regenerate its modules and take new snapshots ([migration](MIGRATION.md#transition-order-and-fingerprints)).
- `IrError` gains `WhiteSpaceInId`, for a state id that holds XML white space, and `RowOrder`, for a transition table out of document order; add their arms to an exhaustive `match` ([migration](MIGRATION.md#error-variants-and-refused-microsteps)).
- `interpret::StepError` gains `IllegalEntry { transitions, reason, state }` and a generated module's `StepError` gains `IllegalEntry { transitions, error }`; add an arm to an exhaustive `match` ([migration](MIGRATION.md#error-variants-and-refused-microsteps)).

### Fixed

- Every interpreter and generated-module call that takes a microstep refuses an entry that would give a state the wrong active children, as `StepError::IllegalEntry`, where 0.3.0 returned that configuration ([migration](MIGRATION.md#error-variants-and-refused-microsteps)).
- README limits the Lean proof of the Unreachable rule to charts that meet `Chart.WF`, and says that tests, not proofs, check that the charts `resolve` accepts meet it.
- README lists the untrusted readers' ASCII rule for identifiers as a departure from the Recommendation, since it refuses valid ids such as `état`.
- Docs: `docs/appendix-d.md` and `lean/README.md` say that a history list `resolve` admits can lead to a configuration that is not legal, and that both engines refuse the microstep that would enter it.

### Changed

- The XML reader names a `<state>`, `<parallel>`, `<final>` or `<history>` without an `id` the id `_state1`, `_state2` and so on (section 3.14), where 0.3.0 refused it as `MissingAttribute` ([migration](MIGRATION.md#ids)).
- The XML writer writes each transition at its place among its state's children.
- Chart JSON writes `children_before` when it is not 0.
- `diff` and `is_equivalent` compare `children_before` by the place it gives the transition.
- `to_xstate` writes no `children_before`, so the chart read back places every transition before its state's children.
- `schema/resolved-chart.layout-1.schema.json` admits any `fingerprint_version` from 1, where it admitted only 1.
- npm: a refusal can carry the kinds `WhiteSpaceInId`, `RowOrder` and `IllegalEntry`.
- npm: chart JSON can carry `children_before`.
- Lean model: `executeTransitionContent` runs a microstep's raises in document order (`Chart.documentOrder`).
- The crate is passively maintained from this release: releases bring security and bug fixes, not new features.

### Added

- `SourceMap` and `ResolvedChart::transition_origin` map a resolved row back to the transition as written, with its extension attributes.
- `ResolvedChart::moves` returns a `MoveMap` of the rows by source and target state, by event name (`rows_matching`) and by offering state (`offered`, `offers`).
- `Statechart::extension_names` lists the extension attribute names of a chart, its states and its transitions.
- `Transition::with_children_before` sets a transition's place among its state's children.
- `compose::compose` joins charts as the regions of one parallel state, prefixing each state id with the part's name, and returns `ComposeError` for parts it cannot join.
- `interpret::configuration_graph` returns the configurations and moves `reachable` visits as a `ConfigurationGraph`, in which every microstep of a run is a path, targetless transitions first, when `is_complete` holds.
- Examples: `annotations` reads a chart's extension attributes, `audit_evidence` records the guard and quorum verdicts a step relied on, and `resume` restores a run from a stored snapshot and finishes it.
- Lean model: `Chart.reaches_legal` proves every configuration a run reaches legal (section 3.11) on charts that meet `Chart.WF` and `Chart.HistorySeparated`.
- Lean model: `ScxmlCore/Examples.lean` gives six well-formed charts whose runs reach illegal configurations.
- Lean model: `Chart.select_spec` proves that, on charts that meet `Chart.WF`, selection is free of conflict and takes every enabled transition that no selected one preempts.

## [0.3.0] - 2026-12-19

### Breaking

- Feature `json` is off by default, leaving `xml`, `validate` and `export` as the default features: enable it by name for `parse_json`, `export::json`, `sanitize::parse_json_untrusted`, the IR's JSON form (`ResolvedChart::to_json`, `from_json`) and `RESOLVED_CHART_SCHEMA` ([migration](MIGRATION.md#building-and-features)).
- The `wasm` feature is removed, and with it the module `wasm`, its functions and the dependencies on `wasm-bindgen` and `js-sys`: the JavaScript bindings are now the npm package `@gnomes/scxml`, one `Chart` class, built from the unpublished crate `scxml-wasm` in `wasm/`. Drop the feature; JavaScript code uses the npm package ([migration](MIGRATION.md#building-and-features)). The removed functions are `wasm_parse_xml`, `wasm_parse_json`, `wasm_validate`, `wasm_validate_all`, `wasm_to_dot`, `wasm_to_mermaid`, `wasm_to_xml`, `wasm_flatten`, `wasm_resolve`, `wasm_xml_to_dot`, `wasm_parse_xstate`, `wasm_to_xstate`, `wasm_simulate_step`, `wasm_available_events`, `wasm_diff` and `wasm_xml_diff`.
- Features `dot` and `flatten` are removed: they gated no code of their own and only turned on feature `export`, which is on by default and holds DOT and flatten, so delete their names from a feature list ([migration](MIGRATION.md#building-and-features)).
- The library builds as an rlib only, no longer also as a cdylib ([migration](MIGRATION.md#building-and-features)).
- Module `simulate` needs feature `interpret` ([migration](MIGRATION.md#building-and-features)).
- Minimum supported Rust is 1.88 (0.2.3: 1.87), because the crate uses let chains; a project on 1.87 stays on `scxml = "0.2"`, which gets no further fixes ([migration](MIGRATION.md#building-and-features)).
- Requirement floors rise: `thiserror` 2.0.21, `serde` 1.0.230 (1.0.229 is yanked), `serde_json` 1.0.157 (RUSTSEC-2026-0650, RUSTSEC-2026-0649, RUSTSEC-2026-0659); `sha2` 0.11.0 is a new dependency; a `--locked` build refuses until `cargo update -p scxml` runs ([migration](MIGRATION.md#building-and-features)).
- `ScxmlError` loses `InvalidStateKind`, `InvalidHistoryKind` and `InvalidTransitionType` (now `InvalidAttribute`); `ScxmlError::UnknownTarget` renames `src` to `state` and gains `transition`; `DuplicateStateId` is `{ id, index }` ([migration](MIGRATION.md#errors)).
- `ScxmlError::ParallelTooFewRegions` is now `ScxmlError::ParallelWithoutRegion`, returned only for a parallel state whose children are all history states; a parallel state of one region is accepted ([migration](MIGRATION.md#errors)).
- `ScxmlError` gains `InvalidAttribute`, `Archive`, `OutputRefused`, `ForbiddenDeclaration`, `UnexpectedElement`, `UnexpectedAttribute`, `MissingElement`, `UnexpectedKey`, `MissingKey`, `InvalidValue`, `XStateMismatch`, `LimitExceeded`, `UnsafeIdentifier`, `UnsafeText`, `UnknownInitial`, `InitialNotDescendant`, `IllegalInitialSet`, `IllegalTargetSet`, `ChildrenNotAllowed`, `InitialNotAllowed`, `InitialActionsWithoutTarget`, `HistoryHasActions`, `ContentNotAllowed`, `EmptyStateId`, `InvalidDelay`, `EmptyEventDescriptor`, `InternalTargetNotDescendant`, `ZeroQuorum`, `ConflictingTransitions`, `FinalInParallel`, `HistorySeveralTransitions`, `HistoryTransitionConditional`, `HistoryTransitionWithoutTarget`, `HistoryTargetOutsideParent`, `HistoryDefaultCycle`, `DuplicateId`, `BlankIfCondition`, `ErrorsOmitted`, `Ir`, `SimQuorumBlocked` and `SimStep`, so an exhaustive `match` needs their arms; it no longer implements `UnwindSafe` or `RefUnwindSafe` ([migration](MIGRATION.md#errors)).
- Refusals that were `Xml` or `XState` text are typed variants with fields (`LimitExceeded`, `UnsafeIdentifier`, `UnsafeText` with a `Field` and a `TextFault`, `InvalidAttribute` and others), with input in an error text escaped and cut at 64 characters, so match the variant, not the text ([migration](MIGRATION.md#errors)).
- `Statechart::initial` and `State::initial` are `Vec<CompactString>`, with an empty list for the default entry, built by `Statechart::with_initial` and `State::with_initial` and read by `entry_ids` ([migration](MIGRATION.md#the-model)).
- `Statechart` gains `script`, `datamodel_language` and `extensions`; `State` gains `initial_actions`, `invokes`, `datamodel`, `donedata` and `extensions`; `Transition` gains `extensions`; `Statechart::definition_version` is removed, so a struct literal names the new fields or uses the constructors ([migration](MIGRATION.md#the-model)).
- `DataItem` replaces `expr` and `src` with `value: Option<DataValue>` ([migration](MIGRATION.md#the-model)).
- Module `action` is private, with `Action`, `ActionKind`, `ActionResolver`, `ActionKindResolver`, `ArchivedAction` and `ArchivedActionKind` at `scxml::model` and the root, and `IfBranch`, `IfBranchResolver` and `ArchivedIfBranch` removed ([migration](MIGRATION.md#the-model)).
- `ActionKind::If` replaces `branches` with `cond`, `else_ifs` and `else_actions` ([migration](MIGRATION.md#the-model)).
- `ActionKind::Send` replaces `event` with `message`, a `SendMessage`, and gains `send_type` and `id` ([migration](MIGRATION.md#the-model)).
- `ActionKind::Assign` replaces `expr` with `value`, a `Content` ([migration](MIGRATION.md#the-model)).
- `ActionKind::Cancel` takes a `ValueOrExpr` ([migration](MIGRATION.md#the-model)).
- `ActionKind::Invoke` and `Action::invoke` are removed for `State::invokes` ([migration](MIGRATION.md#the-model)).
- `ActionKind::Custom` has another discriminant ([migration](MIGRATION.md#the-model)).
- Every model type refuses an unknown JSON key at every level, `parse_json` included, and the chart JSON of `initial`, `if`, `send`, `cancel`, `assign`, `invoke` and data items has a new form ([migration](MIGRATION.md#the-model)).
- `StateIndex::get` returns `Option<&State>`; `iter` yields `(&str, &State)` ([migration](MIGRATION.md#the-model)).
- `set_max_depth` and `max_depth` are removed: each function takes its own `Depth`, up to `Depth::CEILING` (128), and the default stays 64 ([migration](MIGRATION.md#reading-xml-and-json)).
- `parse_xml` refuses a state deeper than 64 while it reads; `parse_xml_with` with `XmlOptions::with_max_depth` reads to 128 ([migration](MIGRATION.md#reading-xml-and-json)).
- `InputLimits` makes `max_input_bytes`, `max_states`, `max_depth`, `max_transitions` and `max_actions` private behind getters and `with_` setters, takes `max_depth` as a `Depth`, and gains `max_targets`, `max_targets_per_transition` and `max_attribute_bytes` ([migration](MIGRATION.md#reading-xml-and-json)).
- The XML reader refuses markup that is not well-formed, an undeclared `gnomes` prefix, unknown unprefixed attributes, an attribute beside its expression form, a misplaced `initial` and an empty or spaced id, which 0.2.3 read, and reads every initial id, `<initial>`, extension attributes, state data models, inline content and every field of `<send>`, `<cancel>` and `<invoke>`, which 0.2.3 did not read ([migration](MIGRATION.md#reading-xml-and-json)).
- The untrusted entries count the entry sets of transitions and history defaults against `max_transitions`, refusing more as `LimitExceeded` of `EntryIds` ([migration](MIGRATION.md#reading-xml-and-json)).
- `validate_liveness` and `validate_liveness_with_index` lose their `state_count` argument ([migration](MIGRATION.md#validation)).
- `ValidationReport::chart_initial` is a list; `ValidationReport` gains `ir_fingerprint`, `fingerprint_version` and `warnings` ([migration](MIGRATION.md#validation)).
- `validate`, `validate_all`, `resolve` and the untrusted readers refuse, where 0.2.3 accepted them, a target or initial list naming a history state when, for some records the history states can hold, replacing each history state by its record or default leaves no legal state specification (W3C SCXML 3.10.2, 3.11; `IllegalTargetSet`, `IllegalInitialSet`), and a history state whose default reaches a cycle of defaults (`HistoryDefaultCycle`) ([migration](MIGRATION.md#validation)).
- `validate`, `validate_all`, `resolve` and the untrusted readers refuse charts 0.2.3 accepted: unknown or misplaced initial ids, target and initial lists that are not a legal state specification (W3C SCXML 3.11), content on states that take none, conditional or several history transitions, blank `<if>` conditions, empty event descriptors, actions nested past 32 levels, delays `IsoDuration::parse` does not read, repeated send and invoke ids, compound or parallel states of history children only, and a `<final>` child of a `<parallel>` (`FinalInParallel`) ([migration](MIGRATION.md#validation)).
- `validate`, `validate_all`, `resolve`, the untrusted readers, `to_xml`, `write_xml`, `to_xstate` and `to_xstate_value` refuse a history state whose transition names no target (`HistoryTransitionWithoutTarget`), which W3C SCXML 3.10 forbids and 0.2.3 accepted ([migration](MIGRATION.md#validation)).
- `resolve`, `validate_structure` and `collect_structural_errors` refuse a state with an empty id (`EmptyStateId`), which 0.2.3 resolved and its structural checks accepted, and `validate` and `validate_all` report it among the structural errors, before liveness ([migration](MIGRATION.md#validation)).
- `resolve` returns `Result<ResolvedChart>` and refuses by name what 0.2.3 dropped without a signal ([migration](MIGRATION.md#resolve-and-the-ir)).
- The IR names states and transitions by their position in its tables instead of by id, and holds each transition once instead of a copy in every state that can take it: lookups are indexing, and `ResolvedChart::check` refuses a position out of range ([migration](MIGRATION.md#resolve-and-the-ir)).
- `ResolvedTransition` loses `event`, `guard`, `actions` and `defined_in`, gains `source`, `descriptors`, `guard_id`, `action_ids` and `exit_entry`, and its `delay` is an `IsoDuration` ([migration](MIGRATION.md#resolve-and-the-ir)).
- `ResolvedState` loses `initial_child`, `on_entry` and `on_exit` and gains `initial`, `default_entry`, `history_default`, `initial_action_ids`, `on_entry_ids`, `on_exit_ids`, `datamodel`, `invoke_ids` and `donedata` ([migration](MIGRATION.md#resolve-and-the-ir)).
- `ResolvedChart` gains `binding`, `datamodel_language`, `initial_entry`, `transitions`, `internal_events`, `guards`, `actions`, `invokes` and `script_id`; its `events` holds event names ([migration](MIGRATION.md#resolve-and-the-ir)).
- The IR's JSON is a versioned envelope (`{"format": "scxml-ir", "layout": 1, "fingerprint": .., "chart": {..}}`) that `ResolvedChart::from_json` reads after checking its structure and fingerprint; a resolved chart stored as JSON by 0.2.3 does not load, so keep the source chart and `resolve` it again ([migration](MIGRATION.md#ir-json-and-rkyv-archives)).
- `from_archived_bytes` returns `scxml::Result` and refuses as `ScxmlError::Archive` ([migration](MIGRATION.md#ir-json-and-rkyv-archives)).
- `ArchivedStatechart`, `ArchivedState`, `ArchivedTransition`, `ArchivedDataItem`, `ArchivedResolvedChart`, `ArchivedResolvedState` and `ArchivedResolvedTransition` change layout, so an archive is written again ([migration](MIGRATION.md#ir-json-and-rkyv-archives)).
- `to_xml` returns `Result<String>` and `write_xml` `Result<()>`, and both refuse, before writing, a chart their reader would refuse or read back as another chart ([migration](MIGRATION.md#export-xml-json-dot-mermaid-flatten)).
- `to_json` and `to_json_string` refuse a state deeper than 128 levels and actions nested past 32 ([migration](MIGRATION.md#export-xml-json-dot-mermaid-flatten)).
- The DOT, Mermaid and XML text written for a chart differs from 0.2.3's: the writers draw and write what 0.2.3 left out (see Fixed), so regenerate any stored export compared byte for byte ([migration](MIGRATION.md#export-xml-json-dot-mermaid-flatten)).
- `Difference::path` is a `DiffPath`, not a `String`; differences are reported at the deepest path ([migration](MIGRATION.md#diff)).
- When two states' transition counts differ, `diff` pairs their transitions by content and reports each one without a partner as removed at `transitions.old[j]` or added at `transitions.new[k]`, and a change in the order of the paired ones at `transitions`, where 0.2.3 reported one change at `transitions.len` ([migration](MIGRATION.md#diff)).
- `to_xstate` returns `scxml::Result<String>` and `to_xstate_value` `scxml::Result<serde_json::Value>`; both refuse a chart whose XState JSON would not read back as the chart, and a machine that would write more than 100,000 copies of actions past each row's first (`LimitExceeded` of `Actions`) ([migration](MIGRATION.md#xstate)).
- The XState readers refuse by typed variants with a JSON Pointer ([migration](MIGRATION.md#xstate)).
- The XState bridge writes SCXML actions as `scxml.<kind>` actions with their fields, delays as milliseconds and each event descriptor once, as its own key; it reads a machine's top-level keys through a state of their own, and refuses the target lists, history defaults and completions XState runs otherwise ([migration](MIGRATION.md#xstate)).
- `Simulator::new` takes the chart and a guard evaluator; `Simulator` has no lifetime parameter; `Simulator::with_guard_fn`, `Simulator::with_index` and `simulate::GuardFn` are removed ([migration](MIGRATION.md#the-simulator)).
- The simulator runs on the reference interpreter, so it follows the W3C algorithm where 0.2.3 approximated it (which active state's transition fires, default entry into descendants, eventless transitions, raised events, event descriptors, timers); `Simulator::send` can return `SimQuorumBlocked` and `SimStep` ([migration](MIGRATION.md#the-simulator)).
- The npm package exports one `Chart` class in place of its 14 functions, throws an `Error` with a `kind` in place of a string, and reads and writes chart JSON with `initial` as a list ([migration](MIGRATION.md#the-npm-package)).

### Security

- `parse_xml` and `parse_untrusted` refuse a state past the depth limit while they read, on a stack of their own: deeply nested documents no longer overflow the stack.
- `parse_untrusted` applies its counts while it reads, refuses a DOCTYPE in any letter case and names over 256 bytes, and no longer panics when an identifier's cut falls inside a multi-byte character.
- The untrusted entries refuse a chart whose resolved form would exceed `max_transitions` or `max_actions`; a 1 MB chart within every count could make `resolve` build hundreds of millions of rows.
- `from_archived_bytes` validates with a bounded depth: a deep archive no longer overflows the stack.
- `to_xml` no longer overflows the stack on deeply nested actions built in code, nor panics on an `<if>` whose branch table does not cover its actions.
- `diff` and `is_equivalent` no longer recurse once per level of states or of actions, so deep nesting costs no call stack.
- `resolve`, `Simulator::send` and every walk up the parent map return on a repeated state id, where a repeated ancestor id looped while memory grew.
- `validate_all` and `collect_structural_errors` stop at 1,000 errors and run linear passes; one state of 1,500 rows on one event gave 1,124,250 errors.
- `validate_liveness` no longer allocates by its caller's count, which panicked on a huge value.
- Dropping a chart, the derived impls, `stats`, `diff`, validation, the writers and the readers keep their own stacks: a chart 100,000 levels deep drops on a 256 KiB stack.
- The interpreter bounds each step's microsteps, actions and queued internal events, refuses a hostile IR before any walk, and removes conflicting transitions in linear work.
- `serde_json` 1.0.157 closes RUSTSEC-2026-0650, reached through `xstate::to_xstate` and `to_xstate_value`; the XState writer now writes each data value from the crate's own reading of it.
- The demo builds its panes from DOM nodes with `textContent` and loads viz.js with a Subresource Integrity hash.

### Fixed

- The XML reader keeps script text's references and inner white space, every `<datamodel>`, a self-closing `<parallel/>`, and a fault's line and column.
- A compound state without `initial` enters its first child that is not a history state, in validation and `resolve`; a history state lists only its own default in `resolve`'s output.
- `validate` accepts a compound state whose initial names a deeper descendant, and two guardless transitions of one state with different delays.
- Unreachability follows the standard's entry rules: a compound or parallel state nothing enters is reported, ancestors of an entered state are not, and every unreachable and deadlocked state is listed.
- A delay with a fraction of seconds resolves to its exact duration.
- A history child of a parallel state no longer counts as a region.
- `validate` no longer reports `Deadlock` for a state in a region of a parallel state when another region holds a transition that can leave it.
- The XML writer writes an empty `<if>` as `<if/>`, tab, LF and CR in attributes as character references, a script with edge white space under `xml:space="preserve"`, and every field of the model: `parse_xml` reads back every document it writes.
- DOT and Mermaid draw every level, initial target and transition and write control characters as `\xHH`; Mermaid writes no id or text it reads as syntax.
- `diff` and `is_equivalent` compare every field of the model.
- `scxml::sanitize` is re-exported with any of `xml`, `json` and `xstate`.
- The rustdoc of `StateBuilder::on_event`, `Transition::targets`, `from_archived_bytes`, the depth limit, `resolve`, `validate`, the simulator and `stats` matches the code.
- `examples/compile_to_dispatcher.rs` writes events and guards as escaped literals and stops with a message on what it cannot dispatch.
- The crate builds and tests with each feature alone, with none and with all; every test, bench and example declares the features it needs.

### Changed

- The types of `compact_str`, `rkyv` and `serde_json` are public API: a major release of any of them is a breaking release of this crate.
- Features `xml`, `json` and `xstate` turn on `validate`.
- The feature `rkyv` builds rkyv with its `alloc` and `bytecheck` features and without its default `std`, so `uuid`, `bytes` and `indexmap` leave the lockfile of a build that has no other use for them; a crate that uses rkyv's std items turns `std` on in its own rkyv requirement ([migration](MIGRATION.md#building-and-features)).
- A parallel state of one region is accepted by `validate`, `resolve` and the untrusted readers.
- `Simulator` enters a target or initial list with every history state replaced by its record or default before the entry set is built (W3C SCXML 3.13), so a list enters the same configuration in any written order and completes each parallel state once ([Appendix D](docs/appendix-d.md#history-states-are-replaced-before-the-entry-set-is-built)).
- `to_xstate` and `to_mermaid` no longer take quadratic time on wide charts.
- On a 500-state chain, parsing takes about 2.4 times as long as in 0.2.3, the DOT export about 2.5 times and the JSON export about 1.5 times (each ratio 1.5 or more in two runs): the reader applies input limits, bounded stacks, W3C rules and typed errors, the DOT export draws a styled node and a labelled edge for every state, and the JSON export writes more fields; validation and the XML export take about as long as in 0.2.3 ([performance](docs/performance.md)).
- `parse_xml` and `sanitize::parse_untrusted` read each tag's attributes once and build no span table, so a 500-state chain parses with 2,020 allocations.
- `validate` parses each transition's event list and delay once and searches reachability by position, so a 500-state chain validates with 2,522 allocations and `validate::warnings` takes 1,000.
- Neither graph export allocates once per state: the DOT export makes the same 11 heap allocations for a linear chain of any length, and the Mermaid export makes 20 for a chain of 500 states, a number that grows only when its tables double.
- The XML export no longer allocates for each transition or each state, and `Statechart::iter_all_states`, `find_state` and `all_state_ids` no longer allocate for each top-level state.
- No public type carries `#[non_exhaustive]`; a breaking change is a new version.
- The crate forbids `unsafe` code in every feature set and denies `unwrap` and `expect` outside tests.
- docs.rs builds with every feature and marks feature-gated items.
- Each GitHub release carries an SBOM for the library and one for the npm bindings.
- CI and the release refuse an npm package whose WebAssembly has an internal function that returns more than one value, a return rustc can miscompile on wasm32 (rust-lang/rust#127318); the release checks the optimised package before it attests the files.

### Added

- `ResolvedChart`, the executable IR: one transition table with typed event descriptors, exit and entry sets by the W3C algorithm (`ExitEntry`, `Domain`), each state's `default_entry`, each history state's typed `history_default`, the chart's `initial_entry` and `internal_events`, interned guard, action and invocation tables, and a canonical order: a chart parsed twice lowers to an equal value; an `ExitEntry` holds the states every record enters, and leaves the regions of a parallel state at or below a history state's parent to the engine.
- `resolve_with` and `ResolveLimits` bound the depth, states, transitions and entry sets `resolve` builds.
- `ResolvedChart::check` and `check_with` refuse a resolved chart `resolve` would not write (`IrError`).
- `ResolvedChart::to_json`, `to_json_string`, `from_json`, `from_json_with` and `from_json_unchecked` write and read the IR as JSON. The envelope names its layout, `IR_LAYOUT` (1), and the readers refuse a layout they do not know; `schema/resolved-chart.layout-1.schema.json` (`RESOLVED_CHART_SCHEMA`) describes it.
- `ResolvedChart::fingerprint` and `canonical_bytes`: a SHA-256 hash of the resolved chart in a canonical form, so equal charts have equal fingerprints. Fingerprints from different releases can be compared while `FINGERPRINT_VERSION` (1) is the same; it changes whenever any chart's canonical form could. `Fingerprint` reads and writes hex.
- `IsoDuration` and `ParseDurationError` (ISO 8601 durations to the nanosecond) and `EventDescriptor` (an event attribute's canonical descriptor list).
- Feature `interpret`: a reference interpreter of the W3C algorithm over the IR, made of `interpret::Machine` with `initial`, `step`, `candidates`, `available`, `fire`, `begin`, `resume` and `diagnose`; `GuardEvaluator` with `quorum_met`, `guards_by_text` and `guard_fn`; `Limits` on microsteps, actions and queued events; timers as `TimerRequest`s; outcomes, microstep traces and snapshots; like the generated engine, it follows the normative text in the five places where Appendix D's pseudocode disagrees with it ([Appendix D](docs/appendix-d.md)).
- `Machine::hold` and `hold_snapshot` check a configuration once and return a `HeldConfiguration`; `Machine::step_held` steps it unchecked into a `HeldStep`; `Machine::initial_held` starts one; `configuration_of` and `snapshot_of` write it out as ids.
- `Machine::step_lean` returns a `LeanStepResult` with no microstep record; `GuardContext::is_active` answers from the active states' positions, and `GuardContext::configuration()` writes the ids only when a guard reads them.
- `Limits::with_guard_errors_as_false`, on the interpreter's and the generated engine's `Limits`: an error from `holds` or `quorum_met` counts as false and queues `error.execution` at selection, as section 5.9.1 requires, while the default still refuses the step with `StepError::Guard`.
- The interpreter and the generated engine replace every history state of a target or initial list by its record or default before they build the entry set (W3C SCXML 3.13), so a list enters the same configuration in any written order and completes each parallel state once ([Appendix D](docs/appendix-d.md#history-states-are-replaced-before-the-entry-set-is-built)).
- The interpreter's configuration check and the generated `Config::from_ids` refuse records no run leaves: history states of one parent recorded from different configurations or only in part, and a record below an inactive parent that records nothing or another configuration (`StepError::Configuration`; `ConfigError::RecordsDisagree` in generated code).
- Both engines run the default content of each history state of one parent whose default a microstep takes, after the parent's `onentry`, in document order of the history states, also when one default names another history state of the parent (W3C SCXML 3.10.2 and 3.13), where Appendix D's pseudocode runs one per parent ([Appendix D](docs/appendix-d.md#each-history-states-default-content-runs)).
- Both engines complete every parallel ancestor whose regions are all final: when the last region to finish is itself a parallel state, each such ancestor raises `done.state.<id>`, innermost first, once.
- Both engines bound a step's work: a microstep is linear in the states it exits and records and the transitions it takes, a selection reads only the active states at or below the state whose rows take the event, a history record is read by its first and last state, and the generated `Config::is_active` answers by position.
- Feature `codegen`: `codegen::generate` and `generate_with` (under the `ResolveLimits` a chart was resolved with) write Rust source whose `Config::step` follows the interpreter and gives its configurations, ordered actions and outcomes.
- The generated module has typed `State`, `Event`, `Guard` and `Transition` enums, `Config::fire`, `begin`, `resume` and `step_lean`, a typed view, delays as `TIMERS` and optional serde snapshots, is `rustfmt`-clean as emitted with or without serde derives, and keeps its tables as constants read by functions of a fixed size.
- `codegen::generate_engine` writes one engine for several chart modules.
- The generated `Config::available_with` lists a row whose guard fails as blocked under the guard error setting.
- `codegen::MAX_CHART_SIZE` (18,002) and `MAX_CHART_SIZE_WITH_SERDE` (9,002): the generator refuses a larger chart as `CodegenError::TooLargeToCompile`; the interpreter runs it.
- `export::graph::state_graph` and `state_graph_with`: a chart's states and transitions as a graph for drawing, described by `schema/state-graph.layout-1.schema.json` (`STATE_GRAPH_SCHEMA`).
- `sanitize::check`, `check_draft`, `check_input_bytes` and `parse_json_untrusted` apply the checks of `parse_untrusted` to a chart from any source; `xstate::parse_xstate_untrusted` is the strict XState entry.
- `parse_xml_with`, `XmlOptions`, `Doctype`, `ParsedXml`, `Span` and `SpanTable`: the XML reader with options, warnings and source positions.
- `parse_json_with`, `xstate::parse_xstate_with` and `xstate::parse_xstate_value_with` read under an `InputLimits`.
- `Depth` and the forms that take one: `validate_with`, `validate_all_with`, `validate_report_with`, `validate_structure_with`, `collect_structural_errors_with`, `to_xml_with`, `write_xml_with`, `xstate::to_xstate_with`, `xstate::to_xstate_value_with`, `Simulator::new_with` and `Simulator::try_new_with`.
- `validate::warnings` and `validate_report_for_input`; a `ValidationReport` holds the chart's fingerprint and warnings.
- `Extension`: extension-namespace attributes on the chart, its states and its transitions are kept, written back by the XML writer and the chart JSON, and reported by `diff`.
- `Statechart::entry_ids` and `State::entry_ids` return the listed initial ids, or the SCXML default when the list is empty, borrowed.
- `ValueOrExpr::value` and `expr` return the text of the arm written; `SendMessage::event_name` returns an event written as itself.
- `from_archived_resolved_bytes`: checked zero-copy access to an archived `ResolvedChart`.
- `from_archived_bytes_with`, `from_archived_resolved_bytes_with` and `ArchiveLimits` bound an archive's bytes.
- `xstate::parse_xstate_with_warnings` and `parse_xstate_value_with_warnings` name what the lenient reading drops.
- `Statechart::walk` visits every state on its own stack; `StateIndex::try_new` indexes every level and refuses a repeated id.
- `DotOptions`, `to_dot_with` and `write_dot_with` draw a folded state as one node.
- The builder's compound and parallel closures take the state's own transitions and actions, children of every kind, targetless and multi-target transitions, and initial lists and content; `StatechartBuilder::try_build` validates.
- `Simulator::try_new`, `configuration`, `pending_timers` and `fire`.
- `MAX_ACTION_DEPTH` in every feature set, and `CompactString` at the crate root.
- `examples/codegen.rs`, `examples/history_modes.scxml`, and crate documentation for the IR, the interpreter and the code generator.
- Results against the W3C SCXML test suite, one line per test, in `tests/w3c/conformance.tsv`, which a test keeps current. Of the 202 tests, 21 pass in both the interpreter and generated code and none fails. The other 181 need what this crate leaves to the application (timers, `<invoke>`, a data model, other I/O processors) or a person to judge them.
- The package includes the 193 W3C tests that run without a person, and the suite's manifest, in `tests/w3c/`. They are under the W3C's BSD licence, not this crate's.
- A property test runs charts from the model generator through the interpreter and through their generated modules, in both engine modes, over seeded event scripts, and compares them line by line.
- The repository holds a Lean 4 model of the core of the interpretation algorithm in `lean/`, outside the crate package, with a proof that on every chart the model admits as well-formed the validator's reachability closure holds every state some run enters, for any events and guards; a CI job builds it, fails on a `sorry` or an axiom past the standard three, and compares the interpreter and the validator with it on stored and generated charts.
- Fuzz target `wasm_bodies` covers the native bodies of the npm class `Chart`; the chart JSON, XML and XState fuzz targets also read and write through the depth forms.
- A generated module depends on the standard library only (plus serde when its snapshots are serializable), never on this crate, and compiles without warnings on Rust 1.85 or newer (`codegen::GENERATED_CODE_MIN_RUST`) in edition 2021 or 2024: a crate that ships one has no scxml dependency and keeps its own minimum Rust.
- The npm package's `Chart` class reads XML, chart JSON and XState under caller-given limits, validates, checks, writes every format, resolves, fingerprints, diffs, draws a structured graph and simulates with the interpreter (each row of `events` names the active leaf that tries the transition and, for a delayed transition, its delay), and the package ships its TypeScript declarations and MIGRATION.md.

## [0.2.3] - 2026-09-13

### Changed

- `quick-xml` 0.41.0 → 0.42.0. Events and names now carry `&str` rather than `&[u8]`, so the XML parser stops re-deriving UTF-8 from input it was handed as `&str`: 8 `from_utf8` calls and 65 byte-string literals are gone. Internal only; `quick-xml` does not appear in this crate's public API.
- Patch bumps: `thiserror` 2.0.19 → 2.0.20, `serde_json` 1.0.150 → 1.0.151, `rkyv` 0.8.17 → 0.8.18, `wasm-bindgen` 0.2.126 → 0.2.128, `js-sys` 0.3.103 → 0.3.105.

### Fixed

- Mermaid export drew every transition once per level of nesting: a compound state re-emitted its children's transitions after they had emitted their own, and a parallel state its grandchildren's again. A chart of 21 transitions rendered 58 edges. Each state now emits its own transitions exactly once, held by two regression tests.

## [0.2.2] - 2026-07-19

### Changed

- `compact_str` 0.9.0 → 0.10.0 (closes #4).
- `quick-xml` 0.40.1 → 0.41.0 (closes #3; carries upstream O(N²) fix on `Attributes` iteration + bounded namespace declarations per element).
- Patch bumps: `serde` 1.0.228 → 1.0.229, `thiserror` 2.0.18 → 2.0.19, `serde_json` 1.0.149 → 1.0.150, `rkyv` 0.8.16 → 0.8.17, `wasm-bindgen` 0.2.121 → 0.2.126, `js-sys` 0.3.98 → 0.3.103.

## [0.2.1] - 2026-05-18

### Added

- WASM binding `resolve(json)` exposing the 0.2.0 `resolve()` function to JS/TS callers.

### Changed

- `quick-xml` 0.39.3 → 0.40.1 (migrated deprecated `Attribute::unescape_value()` to `normalized_value(XmlVersion::Implicit1_0)`).

## [0.2.0] - 2026-05-07

### Added

- `resolve()` → `ResolvedChart`: pre-computed effective transitions per state (own + inherited from ancestors), resolved initial children, sorted event catalog.
- `examples/compile_to_dispatcher.rs`: SCXML → Rust match dispatcher.

### Removed

- **Breaking**: `#[non_exhaustive]` removed from all model types. Enables exhaustiveness checking on enum matches and struct literal construction.

## [0.1.0] - 2026-04-17

First public release. A W3C SCXML statechart library for Rust that parses, validates, visualises, and simulates Harel statecharts. Not a runtime executor; compiled native types handle that.

### Repository

- Generic example workflows scrubbed of project-internal naming.
- README sections reorganised: added Installation, framework-agnostic note, FAQ.
- `types.d.ts` moved from repo root into `demo/` (it documents the WASM consumer surface).
- Cargo.toml metadata: `homepage`, `documentation` URLs added; keywords/categories tuned for discoverability.

### Parse

- W3C SCXML XML via quick-xml (`parse_xml`).
- JSON via serde (`parse_json`).
- Supports `<scxml>`, `<state>`, `<parallel>`, `<final>`, `<history>`, `<transition>`, `<onentry>`, `<onexit>`, `<datamodel>`, `<data>`.
- All W3C executable content elements stored as action descriptors (never evaluated):
  `<cancel>`, `<if>`/`<elseif>`/`<else>`, `<foreach>`, `<script>`, `<invoke>`.

### Model

- `Statechart`, `State` (Atomic, Compound, Parallel, Final, History), `Transition`, `Action` (Raise, Send, Assign, Log, Cancel, If, Foreach, Script, Invoke, Custom descriptors), `IfBranch`, `DataModel`, `DataItem`.
- Named guards (string references, not executable expressions).
- Extensions: `delay` (ISO 8601 duration) and `gnomes:quorum` attributes on transitions.
- `Display` impl for `Statechart`.
- rkyv `Archive`/`Serialize`/`Deserialize` derives on all model types (feature-gated).

### Validate

- **Structural**: duplicate IDs, unknown transition targets, initial state existence, final state constraints, compound/parallel region rules.
- **Liveness**: BFS reachability from initial state deadlock detection with inherited transition awareness (children of compound states with parent-level transitions are not flagged).

### Export

- SCXML XML (roundtrip-capable).
- DOT (Graphviz) with delay, quorum, and entry/exit action labels; deadline transitions
  rendered as dashed red lines.
- Mermaid stateDiagram-v2 with parallel region separators and compound state blocks.
- JSON via serde.
- Flat state/transition lists for frontend rendering.

### Simulate

- Lightweight test executor (`Simulator`) with event sending, guard evaluation (pass-all or custom closure), transition history, and reset.
- Not a production runtime; designed for testing workflow definitions before deployment.

### Build

- `StatechartBuilder` for ergonomic programmatic construction with compound, parallel, entry/exit actions, delay, quorum, and guard support.
- Consuming (`with_*`) and mutating (`set_*`) builder methods on `Transition`.

### Utilities

- **Diff**: structural comparison of two statecharts with path-qualified differences (changed, added, removed).
- **Stats**: `StatechartStats` with state counts by kind, transition counts (total/guarded/deadline), max nesting depth, data item count.
- **Sanitize**: `parse_untrusted()` with configurable input limits (`InputLimits`), DOCTYPE/ENTITY rejection, and identifier validation (`[a-zA-Z0-9_\-\.:]` only).

### WebAssembly

- `wasm-bindgen` bindings: `parseXml`, `parseJson`, `validate`, `toDot`, `toXml`, `flatten`, `xmlToDot` (feature-gated).
- TypeScript type declarations (`demo/types.d.ts`) for all JSON payloads.
- 306 KB optimised WASM binary.

### Demo

- Single-page HTML live editor with Graphviz rendering (viz.js), Mermaid export, and event simulation with state highlighting, guard toggle, and transition history.
- Four built-in examples in the demo: Simple, NPA, Settlement, Parallel.

### Testing

- 166 tests + 12 doc-tests across 9 test suites: unit, roundtrip, W3C conformance subset (15 tests), proptest invariants, rkyv roundtrip, edge cases, XState round-trip, and example file validation.

### Infrastructure

- **CI**: GitHub Actions with format, clippy, tests on Linux/macOS/Windows, benchmarks on 3 platforms, MSRV (1.85), security audit, docs build, coverage with auto-updated badge.
- **Benchmarks**: criterion benchmarks for parse, validate, export (DOT/XML/JSON), flatten, stats, diff, and rkyv (serialize/access/deserialize).
- **Examples**: NPA approval, document lifecycle, settlement, parallel compliance checks.

[Unreleased]: https://github.com/GnomesOfZurich/scxml/compare/v0.5.1...HEAD
[0.5.1]: https://github.com/GnomesOfZurich/scxml/compare/v0.5.0...v0.5.1
[0.5.0]: https://github.com/GnomesOfZurich/scxml/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/GnomesOfZurich/scxml/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/GnomesOfZurich/scxml/compare/v0.2.3...v0.3.0
[0.2.3]: https://github.com/GnomesOfZurich/scxml/compare/v0.2.2...v0.2.3
[0.2.2]: https://github.com/GnomesOfZurich/scxml/compare/v0.2.1...v0.2.2
[0.2.1]: https://github.com/GnomesOfZurich/scxml/compare/v0.2.0...v0.2.1
[0.2.0]: https://github.com/GnomesOfZurich/scxml/compare/v0.1.0...v0.2.0
[0.1.0]: https://github.com/GnomesOfZurich/scxml/releases/tag/v0.1.0
