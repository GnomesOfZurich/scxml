# Security policy

## Reporting a vulnerability

Do not open a public GitHub issue. Email **security@gnomes.ch** with:

- the issue and its impact;
- steps to reproduce, ideally with a minimal SCXML payload;
- the crate version, Rust version and target platform;
- whether you want credit in the public advisory.

We acknowledge receipt within 48 hours and aim to give a fix or mitigation
timeline within 7 days. Once a fix is published, the release notes credit
the reporter unless they ask to stay anonymous.

## Supported versions

Only the latest published minor version receives security fixes. The
crate is passively maintained: releases bring security and bug fixes, not
new features.

| Version | Security fixes |
|---------|----------------|
| 0.5.x | Yes |
| Below 0.5 | No |

## Threat model

The entry points below read charts from untrusted sources (API endpoints,
file uploads, admin editors). Each bounds what it reads and builds. Every other entry point (`parse_xml`, `parse_json`,
`parse_xstate`, `resolve` without limits) assumes a trusted chart.

| Entry point | Input | Bound |
|-------------|-------|-------|
| `sanitize::parse_untrusted` | SCXML XML | `InputLimits`, applied while it reads: `max_input_bytes` (1 MB), `max_states`, `max_transitions`, `max_actions`, `max_targets`, `max_targets_per_transition`, `max_attribute_bytes`, `max_depth` (20 by default, at most 128); no DOCTYPE in any letter case; names and state ids at most 256 bytes; then validation, the identifier and text checks, the size of what `resolve` would build and the steps through the defaults of history states (`max_history_steps`, 1,000,000) |
| `sanitize::parse_json_untrusted` | Chart JSON | The same `InputLimits`; the nesting of the text scanned before it is read; unknown keys refused at every level |
| `xstate::parse_xstate_untrusted` | XState JSON | The same `InputLimits`; the JSON nesting bounded by the depth and action limits; the machines XState runs otherwise than SCXML refused |
| `sanitize::check` | A chart from any source (the model API, an archive, another reader) | The checks of `parse_untrusted` without the byte bound |
| `sanitize::check_draft` | A draft chart, which need not be valid yet | The checks of `check` without validation |
| `sanitize::check_input_bytes` | The length of an input | `max_input_bytes` |
| `ResolvedChart::from_json`, `ResolvedChart::from_json_with` | Resolved chart JSON | `ResolveLimits` (64 MiB of text by default, states, rows, entry sets and steps through history defaults), a nesting scan before the text is read, the closed form, actions at most 32 levels deep, the check of the resolved chart and its stated fingerprint |
| `from_archived_bytes`, `from_archived_resolved_bytes` | rkyv archives | rkyv's validator, bounded to the depth the crate's charts can reach, before any field is read |
| `from_archived_bytes_with`, `from_archived_resolved_bytes_with` | rkyv archives | `ArchiveLimits`: a byte bound (32 MiB by default) before the validator reads, and the state depth |
| `Machine::try_new`, `Machine::try_new_with` | A resolved chart to run; `try_new_with` takes the `ResolveLimits` whose depth limit the check applies | The structural check of the resolved chart before any walk: a parent cycle, a chain past the depth limit or an index outside its table is refused by name. Each step bounds, under the `Limits` of its `Env` (`Env::with_limits`), its microsteps (1,000 by default), the actions it returns (100,000) and its queued internal events (10,000) |
| `codegen::generate` | A resolved chart to compile | The full check of the resolved chart; the output at most `DEFAULT_MAX_OUTPUT_BYTES` (64 MiB) unless `CodegenOptions::with_max_output_bytes` sets another. Review source generated from an untrusted chart like any other code before compiling it |
| `Chart.fromXml`, `Chart.fromJson`, `Chart.fromXstate`, `Chart.validateXml` (npm) | XML, chart JSON or XState JSON from a browser or a server | The untrusted readers' bounds under limits the caller may pass (`maxInputBytes`, `maxJsonBytes`, `maxStates`, `maxDepth`, `maxTransitions`, `maxActions`, `maxTargets`, `maxTargetsPerTransition`, `maxHistorySteps`, `maxAttributeBytes`) |

The threats it mitigates:

| Threat | Mitigation |
|--------|------------|
| XML bombs (XXE, billion laughs, entity expansion) | The reader expands no entity: a reference other than a character reference or one of XML's five predefined entities is an error. `parse_untrusted` refuses any DOCTYPE. |
| Memory exhaustion (oversized input) | The byte and count bounds above (by default 1 MB, 10,000 states, 100,000 transitions), applied while the input is read, and a bound on what `resolve` builds. |
| Long validation (history states whose defaults share or chain long lists) | The untrusted readers stop at `max_history_steps`. Validation and `resolve` without limits do not stop, and their time grows with the square of such a chart, or faster. So can the memory of `validate_all`: an invalid chart of 1 MB can take about 2 GB. |
| Stack overflow (deep nesting) | The depth and action bounds above (`max_depth` 20 by default). Readers, walkers, writers, checks and drops keep their own stacks. |
| Identifier injection | State ids, event names, guard names, targets, action names and data item ids hold only `A-Z a-z 0-9 _ - . :`. Free-form fields (expressions, URIs, labels) refuse control characters. |
| Export injection | The writers refuse a chart their readers would read as another. DOT and Mermaid escape every name and text. |
| Code execution | The `Statechart` model is inert data. Guards are string names, never evaluated. `<script>` and `<invoke>` are stored as descriptors, never executed. `#![forbid(unsafe_code)]` is enforced. |

`Statechart` holds no executable code, closures or function pointers. The
caller decides what guard names mean and what actions do. That separation is
the security boundary.

The npm `Chart.fromXml`, `Chart.fromJson` and `Chart.fromXstate` refuse
input over a limit or with unsafe text, but do not validate: `chart.check()`
runs the checks of the untrusted entries, and `chart.validate()` lists every
error under the chart's `maxDepth` and `maxHistorySteps`.

`compose::compose` applies no limits: its chart is two levels deeper than
its deepest part and holds every part's states, so run `sanitize::check` on
it when a part came from outside. `cut::cut` applies none either, and
`cut::narrow` cuts and validates once for each state around the finding.

A release run restores no build cache, and the workflow check refuses one.

## Out of scope

These are not vulnerabilities in this crate:

- `parse_xml()`, the unchecked parser, used on untrusted input. Use
  `parse_untrusted()`.
- Bugs in consumers of the model, such as an application that evaluates a
  guard string as JavaScript.
- Denial of service under deliberately permissive `InputLimits`.
- Issues in Graphviz, Mermaid or other tools that read the exporters'
  output.
