#![warn(missing_docs)]
#![forbid(unsafe_code)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]

//! # scxml: W3C SCXML statecharts
//!
//! Parse, validate, compose, resolve, export and simulate Harel statecharts
//! in the W3C SCXML model. A chart is data: guards and actions are names the
//! calling code resolves.
//!
//! The default build is an inert document model. It lowers a chart to an
//! executable IR ([`ResolvedChart`]) but never evaluates a guard or runs an
//! action. Two features add execution:
//!
//! * `interpret`: a reference interpreter over the IR. It takes guards from
//!   the caller's evaluator and hands actions back to the caller. The
//!   `simulate` module, a test executor for checking a chart, is a thin
//!   client of it.
//! * `codegen`: generates the source of a Rust module from the IR.
//!
//! Compiled or generated native types are the fast path.
//!
//! ## Quick start
//!
//! ```rust
//! # #[cfg(all(feature = "xml", feature = "validate", feature = "export"))]
//! # {
//! use scxml::{parse_xml, validate, export};
//!
//! let xml = r#"
//!     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
//!         <state id="draft">
//!             <transition event="submit" target="review"/>
//!         </state>
//!         <state id="review">
//!             <transition event="approve" target="done"/>
//!         </state>
//!         <final id="done"/>
//!     </scxml>
//! "#;
//!
//! let chart = parse_xml(xml).unwrap();
//! validate(&chart).unwrap();
//! let dot = export::dot::to_dot(&chart);
//! assert!(dot.contains("draft"));
//! # }
//! ```
//!
//! ## The resolved IR
//!
//! [`resolve()`] lowers a chart to a [`ResolvedChart`]: every state with its
//! transitions in priority order, the domain and entry set of each
//! transition, history defaults, and interned tables of guards, actions and
//! invocations. Its [`fingerprint`](ResolvedChart::fingerprint) names the
//! behaviour: two charts that resolve to one IR share it.
//!
//! ```rust
//! use scxml::{State, Statechart, Transition, resolve};
//!
//! let mut draft = State::atomic("draft");
//! draft.transitions.push(Transition::new("submit", "done"));
//! let chart = Statechart::new("draft", vec![draft, State::final_state("done")]);
//! let ir = resolve(&chart).unwrap();
//! assert_eq!(ir.states.len(), 2);
//! assert_eq!(ir.transitions.len(), 1);
//! assert_eq!(ir.fingerprint(), resolve(&chart).unwrap().fingerprint());
//! ```
//!
//! ## The interpreter
//!
//! With `interpret`, a `Machine` (`interpret::Machine`) steps the IR. It
//! takes a configuration and an event, asks the caller's evaluator for
//! guards and quorums, and returns the next configuration and the actions
//! to run, in order. The caller keeps the configuration.
//!
//! ```rust
//! # #[cfg(feature = "interpret")]
//! # {
//! use scxml::interpret::{Env, Event, Machine, guards_by_text};
//! use scxml::{State, Statechart, Transition, resolve};
//!
//! let mut draft = State::atomic("draft");
//! draft.transitions.push(Transition::new("submit", "done"));
//! let ir = resolve(&Statechart::new("draft", vec![draft, State::final_state("done")])).unwrap();
//! let machine = Machine::try_new(&ir).unwrap();
//! let guards = guards_by_text(|_| true, |_| true);
//! let env = Env::new(&guards);
//! let start = machine.initial(&env).unwrap();
//! assert_eq!(start.configuration.active, ["draft"]);
//! let next = machine.step(&start.configuration, &Event::new("submit"), &env).unwrap();
//! assert_eq!(next.configuration.active, ["done"]);
//! # }
//! ```
//!
//! ## The code generator
//!
//! With `codegen`, `codegen::generate` writes a Rust module from the IR:
//! enums of its states and events, its tables, and an engine that steps
//! them with the interpreter's semantics.
//!
//! ```rust
//! # #[cfg(feature = "codegen")]
//! # {
//! use scxml::codegen::{CodegenOptions, generate};
//! use scxml::{State, Statechart, Transition, resolve};
//!
//! let mut idle = State::atomic("idle");
//! idle.transitions.push(Transition::new("start", "running"));
//! let ir = resolve(&Statechart::new("idle", vec![idle, State::atomic("running")])).unwrap();
//! let source = generate(&ir, &CodegenOptions::default()).unwrap();
//! assert!(source.contains("pub enum State {"));
//! assert!(source.contains("    Running,"));
//! # }
//! ```
//!
//! ## Features
//!
//! Always compiled: the model ([`Statechart`], [`State`], [`Transition`],
//! [`Action`]), the [`builder`], [`resolve()`] with the IR types and
//! [`ResolvedChart::fingerprint`], [`compose`], [`mod@cut`], [`StateIndex`], [`diff`] and
//! [`stats()`]. Everything else is behind a feature:
//!
//! | Feature | Default | What it gates |
//! |---|---|---|
//! | `xml` | yes | `parse_xml`, `parse::xml`, `sanitize::parse_untrusted`; with `export`, the XML exporter `export::xml`. Turns on `validate`. |
//! | `json` | no | `parse_json`, `parse_json_with` (depth limit and byte bound of an `InputLimits`), `parse::json`, `sanitize::parse_json_untrusted`; the IR's JSON form (`ResolvedChart::to_json`, `to_json_string`, `from_json` and its forms) and `RESOLVED_CHART_SCHEMA`; with `export`, the JSON exporter `export::json`. Turns on `validate`. |
//! | `validate` | yes | the `validate` module; `validate`, `validate_all`, `validate_report`, `validate_report_with_hash`; `validate_with`, `validate_all_with`, `validate_report_with` (the caller's depth limit); with a parser feature, `validate_all_within` (the depth limit and the bound on steps through history defaults of an `InputLimits`) |
//! | `export` | yes | the `export` module (DOT, Mermaid, the state graph; XML and JSON with their parser features) and `flatten` |
//! | `rkyv` | no | rkyv `Archive`, `Serialize` and `Deserialize` on the model and resolved types; `from_archived_bytes`, `from_archived_resolved_bytes`, their `_with` forms, `ArchiveLimits` |
//! | `xstate` | no | XState v5 machine JSON: `parse_xstate`, `to_xstate` and the `xstate` module with `xstate::parse_xstate_untrusted`. Readers that also return what they dropped: `xstate::parse_xstate_with_warnings`, `xstate::parse_xstate_value_with_warnings`, `xstate::parse_xstate_with` (depth limit and byte bound of an `InputLimits`), `xstate::parse_xstate_value_with` (its depth limit). Writers: `xstate::to_xstate_with`, `xstate::to_xstate_value_with` (the caller's depth limit). Turns on `validate`. |
//! | `interpret` | no | the `interpret` module (reference interpreter over the IR) and its client `simulate` |
//! | `codegen` | no | the `codegen` module (Rust source from the IR) |
//!
//! The `sanitize` module (`InputLimits`, `check`, `check_draft`,
//! `check_input_bytes`) is compiled with any of `xml`, `json` and `xstate`.
//! `check_draft` runs the limit and text passes on a draft that need not be
//! valid yet.
//!
//! Unsafe code is forbidden in every feature set. Clippy denies `unwrap` and
//! `expect` in library code.

/// Doc-tests for the Rust code blocks of the README.
#[cfg(doctest)]
mod readme;

/// Ergonomic statechart construction.
pub mod builder;
#[cfg(feature = "codegen")]
pub mod codegen;
pub mod compose;
pub mod cut;
/// The bounded depth type of the depth limits.
mod depth;
/// Semantic comparison of two statecharts.
pub mod diff;
/// Error types for parsing, validation, and simulation.
pub mod error;
#[cfg(feature = "interpret")]
pub mod interpret;
/// Core model types: Statechart, State, Transition, Action, DataModel.
pub mod model;
/// Parsers for statechart definition formats.
pub mod parse;
pub mod resolve;
/// Test executor for event simulation, a client of the interpreter
/// (feature `interpret`).
pub mod simulate;
/// Summary metrics for a statechart.
pub mod stats;

/// Structural, liveness, and semantic validation.
#[cfg(feature = "validate")]
pub mod validate;

/// Input sanitization for untrusted statecharts (re-exported from [`parse::sanitize`]).
///
/// Compiled with any of the `xml`, `json` and `xstate` features. `check`
/// applies the same limits and checks to a chart from any source:
///
/// ```rust
/// use scxml::sanitize::{InputLimits, check};
/// use scxml::{State, Statechart, Transition};
///
/// let mut a = State::atomic("a");
/// a.transitions.push(Transition::new("go", "b"));
/// let chart = Statechart::new("a", vec![a, State::final_state("b")]);
/// assert!(check(&chart, &InputLimits::default()).is_ok());
/// ```
#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
#[doc(inline)]
pub use parse::sanitize;

/// Pre-built state index for O(1) lookups.
pub mod index;

/// Export statecharts to DOT, Mermaid, the state graph, XML, and JSON.
#[cfg(feature = "export")]
pub mod export;

/// Flat state/transition lists for frontend rendering.
#[cfg(feature = "export")]
pub mod flatten;

#[cfg(feature = "xstate")]
pub mod xstate;

/// Default maximum nesting depth of the state tree.
///
/// A top-level state is at depth 0, and the limit is the greatest depth that
/// is kept: the default of 64 allows 65 levels of states. The parser and every
/// walker of the state tree count depth this way.
///
/// Each function takes its depth limit from its own arguments: there is no
/// limit shared by the process. `parse_xml` and `parse_json` refuse a
/// document nested deeper than this limit, as do `parse_xml_with` with
/// `XmlOptions::default()` and `xstate::parse_xstate`,
/// `xstate::parse_xstate_value` and their `_with_warnings` forms;
/// `parse_xml_with` with `XmlOptions::with_max_depth` and no limits reads
/// to the depth it is given, up to [`Depth::CEILING`], and bounds nothing
/// else that `parse_xml` does not. `validate`, `validate_all`,
/// `validate_report`, `validate_report_with_hash`,
/// `validate::structural::validate_structure` and
/// `collect_structural_errors`, `builder::StatechartBuilder::try_build`
/// (through `validate`) and [`resolve()`] refuse a chart with a state
/// deeper than it, and so does the simulator, `simulate::Simulator::new`
/// and `try_new`. `to_xml`, `write_xml`, `to_xstate` and
/// `xstate::to_xstate_value` refuse a chart built another way (in code, or
/// deserialized) that lies deeper (`DepthLimitExceeded`). Each of them has
/// a form that takes a [`Depth`] in its place, up to [`Depth::CEILING`]:
/// `validate_with`, `validate_all_with`, `validate_report_with`,
/// `validate::structural::validate_structure_with` and
/// `collect_structural_errors_with`, [`resolve_with`] (through
/// [`ResolveLimits::with_max_depth`]), `simulate::Simulator::new_with` and
/// `try_new_with`, `export::xml::to_xml_with` and `write_xml_with`, and
/// `xstate::to_xstate_with` and `xstate::to_xstate_value_with`; the XState
/// readers have `xstate::parse_xstate_with` and
/// `xstate::parse_xstate_value_with`, and `try_build` has `build` then
/// `validate_with`. What the writers write at a depth reads back through
/// `parse_xml_with` and `xstate::parse_xstate_with` at the same depth, the
/// XState text within the reader's byte bound. The checks of a resolved
/// chart apply this limit through `ResolveLimits::default()`:
/// `ResolvedChart::check` and `from_json`, `interpret::Machine::try_new`,
/// `interpret::initial` and `step`, `export::graph::state_graph` and
/// `codegen::generate`. Each has a form that takes `ResolveLimits`:
/// `check_with`, `from_json_with`, `Machine::try_new_with` (then
/// `Machine::initial` or `step`), `state_graph_with` and
/// `codegen::generate_with`, so that a chart resolved deeper through
/// `resolve_with` is checked, run, drawn and generated under the limits it
/// was resolved with. [`StateIndex`], `flatten`,
/// [`diff`], [`stats()`] and the DOT and Mermaid exporters take no limit
/// and cover every level.
/// `from_archived_bytes` derives its validation bound from it. The
/// untrusted entries (`sanitize::parse_untrusted`,
/// `sanitize::parse_json_untrusted`, `xstate::parse_xstate_untrusted`) and
/// `sanitize::check` apply `InputLimits::max_depth` (20 by default), which
/// may lie anywhere up to [`Depth::CEILING`], and so do the readers that take
/// an `InputLimits` and run no check on the chart they read:
/// `parse_json_with` and `xstate::parse_xstate_with`, which bound nothing
/// else but the input bytes, `xstate::parse_xstate_value_with`, which bounds
/// nothing else, and `parse_xml_with` with limits, which also
/// applies every count and the attribute length of `InputLimits` while it
/// reads, and refuses names over 256 bytes and extension markup it neither
/// reads nor keeps.
pub const DEFAULT_MAX_DEPTH: usize = 64;

/// The version of this crate, as its manifest gives it.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// A chart carries no definition version.
///
/// ```compile_fail
/// let chart = scxml::Statechart::new("a", Vec::new());
/// let _ = chart.definition_version;
/// ```
mod definition_version_is_gone {}

/// No depth limit is shared by the process.
///
/// ```compile_fail
/// scxml::set_max_depth(3);
/// ```
mod the_process_wide_depth_limit_is_gone {}

/// A default build has no simulator: it is a client of the interpreter.
#[cfg_attr(
    not(feature = "interpret"),
    doc = "```compile_fail\nlet _ = scxml::simulate::Simulator::new;\n```"
)]
mod the_simulator_is_not_in_a_default_build {}

/// The identifier type of the model is named at the crate root.
///
/// ```rust
/// let id: scxml::CompactString = "draft".into();
/// let state = scxml::State::atomic(id.clone());
/// assert_eq!(state.id, id);
/// ```
mod the_root_names_compact_string {}

/// The refusals of the IR's check are named at the crate root.
///
/// ```rust
/// use scxml::{DerivedField, IrError, IrTable, ScxmlError};
///
/// let refusal = IrError::OutOfRange {
///     table: IrTable::Actions,
///     index: 3,
///     state: None,
///     transition: None,
/// };
/// let wrapped: ScxmlError = refusal.into();
/// assert!(matches!(wrapped, ScxmlError::Ir(IrError::OutOfRange { table: IrTable::Actions, .. })));
/// let field = DerivedField::Domain;
/// assert_eq!(field.to_string(), "the domain");
/// ```
mod the_root_names_the_errors_of_the_ir_check {}

/// The XML reader with its options is named at the crate root.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::sanitize::InputLimits;
/// use scxml::{Doctype, ParsedXml, Span, SpanTable, XmlOptions, parse_xml_with};
///
/// let options = XmlOptions::untrusted(InputLimits::default());
/// assert_eq!(options.doctype(), Doctype::Refuse);
/// let parsed: ParsedXml = parse_xml_with(
///     r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///            <state id="a"><unknown/></state>
///        </scxml>"#,
///     &options,
/// )
/// .unwrap();
/// assert_eq!(parsed.warnings.len(), 1);
/// let spans: &SpanTable = &parsed.spans;
/// let _: Option<Span> = spans.state(scxml::StateId::new(0));
/// # }
/// ```
mod the_root_names_the_xml_reader_with_its_options {}

/// The parts of a history state's default are named at the crate root.
///
/// ```rust
/// use scxml::{
///     HistoryDefaultEntry, HistoryDefaultTargets, HistoryKind, State, Statechart, Transition,
///     resolve,
/// };
///
/// let mut parent = State::compound(
///     "p",
///     "a",
///     vec![State::atomic("a"), State::history("h", HistoryKind::Shallow)],
/// );
/// parent.children[0].transitions.push(Transition::new("go", "h"));
/// let ir = resolve(&Statechart::new("p", vec![parent])).unwrap();
/// let history = ir.states.iter().find(|s| s.id == "h").unwrap();
/// let default = history.history_default.as_ref().unwrap();
/// assert_eq!(default.targets, HistoryDefaultTargets::ParentsDefault);
/// assert_eq!(default.entry, HistoryDefaultEntry::ParentsDefault);
/// ```
mod the_root_names_the_history_default_types {}

/// The extension data of the chart, a state and a transition is named at the
/// crate root.
///
/// ```rust
/// use scxml::{CompactString, Extension, State, Statechart};
///
/// let mut chart = Statechart::new("a", vec![State::final_state("a")]);
/// chart.extensions.push(Extension {
///     name: CompactString::from("reserved"),
///     value: "kept".into(),
/// });
/// assert_eq!(chart.extensions[0].value, "kept");
/// ```
mod the_root_names_the_extension_data {}

/// The index lends a state by one reference, and its iterator pairs each id
/// with one.
///
/// ```rust
/// use scxml::{State, StateIndex, Statechart};
///
/// let chart = Statechart::new("a", vec![State::atomic("a"), State::final_state("b")]);
/// let index = StateIndex::new(&chart);
/// let s: &State = index.get("a").unwrap();
/// assert_eq!(s.id, "a");
/// for (id, state) in index.iter() {
///     let state: &State = state;
///     assert_eq!(state.id, id);
/// }
/// ```
mod the_index_lends_a_state_by_one_reference {}

// Re-export top-level API.
pub use compact_str::CompactString;
pub use depth::Depth;
pub use error::{Cause, Field, IdKind, Limit, Result, ScxmlError, TextFault, Warning, XStateGap};
pub use index::StateIndex;
pub use model::action::MAX_ACTION_DEPTH;
pub use model::statechart::Extension;
pub use model::{
    Action, ActionKind, Binding, Content, DataItem, DataModel, DataValue, DoneData, ElseIf,
    HistoryKind, Invoke, InvokeData, InvokeSource, Param, ParamValue, SendMessage, State,
    StateKind, Statechart, Transition, TransitionType, ValueOrExpr,
};
#[cfg(feature = "json")]
pub use parse::json::parse_json_with;
#[cfg(feature = "xml")]
pub use parse::xml::{
    Doctype, IdReference, Located, ParsedXml, Position, Span, SpanTable, XmlOptions,
    parse_xml_located, parse_xml_with,
};
#[cfg(feature = "json")]
pub use resolve::RESOLVED_CHART_SCHEMA;
pub use resolve::{
    ActionId, DerivedField, Domain, EventDescriptor, ExitEntry, FINGERPRINT_VERSION, Fingerprint,
    GuardId, HistoryDefault, HistoryDefaultEntry, HistoryDefaultTargets, HistoryTarget, IR_LAYOUT,
    InvokeId, IrError, IrIndex, IrTable, IsoDuration, IsoDurationParts, ParseDurationError,
    ParseFingerprintError, ResolveLimits, ResolvedChart, ResolvedInvoke, ResolvedState,
    ResolvedTransition, StateId, TransitionId, Unresolvable, resolve, resolve_with,
};
pub use stats::{StatechartStats, stats};

#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
pub use validate::validate_all_within;
#[cfg(all(feature = "validate", feature = "xml"))]
pub use validate::{Diagnosis, diagnose, validate_report_for_input};
#[cfg(feature = "validate")]
pub use validate::{
    ValidationReport, validate, validate_all, validate_all_with, validate_report,
    validate_report_with, validate_report_with_hash, validate_with,
};

#[cfg(feature = "export")]
pub use flatten::{FlatState, FlatTransition, flatten};

/// Parse a W3C SCXML XML string into a [`Statechart`].
#[cfg(feature = "xml")]
pub fn parse_xml(xml: &str) -> Result<Statechart> {
    parse::xml::parse_xml(xml)
}

/// Parse a JSON string into a [`Statechart`].
#[cfg(feature = "json")]
pub fn parse_json(json: &str) -> Result<Statechart> {
    parse::json::parse_json(json)
}

/// Parse an XState v5 machine JSON string into a [`Statechart`]; see
/// [`xstate::parse_xstate`], which it calls, for what is read and refused.
#[cfg(feature = "xstate")]
pub fn parse_xstate(json: &str) -> Result<Statechart> {
    xstate::import::parse_xstate(json)
}

/// Export a [`Statechart`] to XState v5 machine JSON (pretty-printed); see
/// [`xstate::to_xstate`], which it calls, for what is written and refused.
#[cfg(feature = "xstate")]
pub fn to_xstate(chart: &Statechart) -> Result<String> {
    xstate::export::to_xstate(chart)
}

/// Access an archived [`Statechart`] in `bytes`, after checking its byte layout.
///
/// This is the checked way to read an archive from a source you do not
/// control (a cache, a memory-mapped file, the network). It validates the
/// bytes with rkyv 0.8's validator, `rkyv::api::access_with_context` with an
/// `rkyv::validation::archive::ArchiveValidator` whose subtree depth is
/// bounded, so an archive nested too deeply is refused with an error instead
/// of overflowing the stack during validation. `rkyv::api::high::access` runs
/// the same validator without a depth bound; do not use it on untrusted bytes.
/// A refusal is [`ScxmlError::Archive`] with rkyv's message.
///
/// The bound is this call's own, derived from the state depth limit
/// [`DEFAULT_MAX_DEPTH`] and the action nesting bound [`MAX_ACTION_DEPTH`]:
/// the deepest path the validator enters in an archive of states nested to
/// that limit (the limit plus one levels, one subtree each) whose actions
/// nest to that bound (two subtrees a level below a top-level action, the
/// path through an `<elseif>` branch), plus the subtrees outside the two
/// nestings, plus one. The archive of a chart that `parse_xml` accepts is
/// accepted; an archive that needs more levels is refused.
///
/// The buffer must be aligned for the archived types. Serialize into and read
/// from an `rkyv::util::AlignedVec`, or build rkyv with its `unaligned`
/// feature. A misaligned buffer is refused with an error.
///
/// The check covers the byte layout only, not what the chart says. Deserialize
/// the chart and run `scxml::sanitize::check` on it (available with the
/// `xml`, `json` or `xstate` feature) before you trust it.
///
/// It bounds no length of `bytes`. [`from_archived_bytes_with`] takes the
/// bounds as [`ArchiveLimits`]: a byte bound checked before the validator
/// runs, and the state depth the validator's bound is derived from.
#[cfg(feature = "rkyv")]
pub fn from_archived_bytes(bytes: &[u8]) -> Result<&model::statechart::ArchivedStatechart> {
    access_archive(bytes, DEFAULT_MAX_DEPTH)
}

/// The bounds of [`from_archived_bytes_with`] and
/// [`from_archived_resolved_bytes_with`]: the length of the archive in bytes,
/// and the state depth the validator's subtree bound is derived from. Build
/// with `ArchiveLimits::default()` and the `with_` setters.
///
/// ```rust
/// use scxml::{ArchiveLimits, Depth};
///
/// let limits = ArchiveLimits::default().with_max_depth(Depth::new(20).unwrap());
/// assert_eq!(limits.max_depth().get(), 20);
/// assert_eq!(limits.max_bytes(), ArchiveLimits::default().max_bytes());
/// ```
#[cfg(feature = "rkyv")]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ArchiveLimits {
    max_bytes: usize,
    max_depth: Depth,
}

#[cfg(feature = "rkyv")]
impl ArchiveLimits {
    /// The longest archive accepted, in bytes (default: 32 MiB). A longer
    /// one is refused before the validator reads it.
    ///
    /// The default is the archive of a chart at every count of the default
    /// `InputLimits` (10,000 states, 100,000 transitions with one target
    /// each, 100,000 actions, every string stored out of line), rounded up
    /// to a power of two. A caller who archives larger charts raises it.
    pub const fn max_bytes(&self) -> usize {
        self.max_bytes
    }

    /// The same limits with another [`max_bytes`](Self::max_bytes).
    pub const fn with_max_bytes(mut self, value: usize) -> Self {
        self.max_bytes = value;
        self
    }

    /// The state depth the validator's subtree bound is derived from
    /// (default: [`Depth::DEFAULT`], the depth of [`DEFAULT_MAX_DEPTH`]), as
    /// [`from_archived_bytes`] derives its own: an archive whose states nest
    /// deeper than this, on the deepest path its actions take, is refused.
    /// The resolved chart is flat, so [`from_archived_resolved_bytes_with`]
    /// does not read it.
    pub const fn max_depth(&self) -> Depth {
        self.max_depth
    }

    /// The same limits with another [`max_depth`](Self::max_depth).
    pub const fn with_max_depth(mut self, value: Depth) -> Self {
        self.max_depth = value;
        self
    }
}

#[cfg(feature = "rkyv")]
impl Default for ArchiveLimits {
    fn default() -> Self {
        Self {
            max_bytes: DEFAULT_MAX_ARCHIVE_BYTES,
            max_depth: Depth::DEFAULT,
        }
    }
}

/// The default of [`ArchiveLimits::max_bytes`]: 32 MiB.
#[cfg(feature = "rkyv")]
const DEFAULT_MAX_ARCHIVE_BYTES: usize = 32 * 1024 * 1024;

/// Refuse an archive longer than `limits.max_bytes()`, before it is read.
#[cfg(feature = "rkyv")]
fn check_archive_bytes(bytes: &[u8], limits: &ArchiveLimits) -> Result<()> {
    if bytes.len() > limits.max_bytes {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: limits.max_bytes,
            actual: bytes.len(),
        });
    }
    Ok(())
}

/// [`from_archived_bytes`] under `limits`.
///
/// An archive longer than [`ArchiveLimits::max_bytes`] is refused first,
/// before the validator reads it, as [`ScxmlError::LimitExceeded`] of
/// [`Limit::InputBytes`] with the length as `actual`. The validator's subtree
/// bound is derived from [`ArchiveLimits::max_depth`] as
/// [`from_archived_bytes`] derives its own from [`DEFAULT_MAX_DEPTH`], so
/// under the default limits the two accept the same archives below the byte
/// bound. Every other refusal is [`ScxmlError::Archive`] with rkyv's message.
///
/// ```rust
/// use scxml::{ArchiveLimits, Depth, Limit, ScxmlError, State, Statechart};
///
/// let chart = Statechart::new("a", vec![State::final_state("a")]);
/// let bytes = rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(
///     &chart,
///     rkyv::util::AlignedVec::<16>::new(),
/// )
/// .unwrap();
/// let limits = ArchiveLimits::default().with_max_depth(Depth::new(20).unwrap());
/// assert!(scxml::from_archived_bytes_with(&bytes, &limits).is_ok());
///
/// let small = limits.with_max_bytes(bytes.len() - 1);
/// assert!(matches!(
///     scxml::from_archived_bytes_with(&bytes, &small),
///     Err(ScxmlError::LimitExceeded { what: Limit::InputBytes, .. })
/// ));
/// ```
#[cfg(feature = "rkyv")]
pub fn from_archived_bytes_with<'a>(
    bytes: &'a [u8],
    limits: &ArchiveLimits,
) -> Result<&'a model::statechart::ArchivedStatechart> {
    check_archive_bytes(bytes, limits)?;
    access_archive(bytes, limits.max_depth.get())
}

/// Access an archived resolved chart in `bytes`, after checking its byte
/// layout.
///
/// The checked way to load the form a runtime or code generator executes
/// from a source you do not control, with the validator of
/// [`from_archived_bytes`]: rkyv 0.8's validator with its subtree depth
/// bounded, so an archive nested too deeply is refused with
/// [`ScxmlError::Archive`] instead of overflowing the stack.
///
/// The resolved chart is flat where the model nests: its states, transitions
/// and invocations sit in their own vectors and refer to each other by id, so
/// state depth adds nothing to the archive's nesting. Its one recursive part
/// is the action table, `ResolvedChart::actions`, whose actions nest to
/// [`MAX_ACTION_DEPTH`] as in the model. The bound is therefore the model's
/// bound for a chart of top-level states only, which covers that path and
/// every shallower one.
///
/// The alignment rule and the limit of the check are those of
/// [`from_archived_bytes`]: serialize into and read from an
/// `rkyv::util::AlignedVec`, and the check covers the byte layout only, not
/// what the chart says.
#[cfg(feature = "rkyv")]
pub fn from_archived_resolved_bytes(bytes: &[u8]) -> Result<&resolve::ArchivedResolvedChart> {
    access_bounded(bytes, archive_depth_bound(0))
}

/// [`from_archived_resolved_bytes`] under `limits`: an archive longer than
/// [`ArchiveLimits::max_bytes`] is refused first, before the validator reads
/// it, as [`ScxmlError::LimitExceeded`] of [`Limit::InputBytes`] with the
/// length as `actual`; then the validator of [`from_archived_resolved_bytes`]
/// runs with its own bound. [`ArchiveLimits::max_depth`] is not read: the
/// resolved chart is flat, and state depth adds nothing to its nesting.
#[cfg(feature = "rkyv")]
pub fn from_archived_resolved_bytes_with<'a>(
    bytes: &'a [u8],
    limits: &ArchiveLimits,
) -> Result<&'a resolve::ArchivedResolvedChart> {
    check_archive_bytes(bytes, limits)?;
    from_archived_resolved_bytes(bytes)
}

/// Access an archived chart in `bytes` with the validator of
/// [`from_archived_bytes`], its subtree depth bounded by
/// [`archive_depth_bound`] for states nested to `state_depth`.
#[cfg(feature = "rkyv")]
fn access_archive(
    bytes: &[u8],
    state_depth: usize,
) -> Result<&model::statechart::ArchivedStatechart> {
    access_bounded(bytes, archive_depth_bound(state_depth))
}

/// Access an archived `T` in `bytes` with rkyv's validator, its subtree depth
/// bounded by `bound`.
#[cfg(feature = "rkyv")]
fn access_bounded<'a, T>(bytes: &'a [u8], bound: usize) -> Result<&'a T>
where
    T: rkyv::Portable
        + rkyv::bytecheck::CheckBytes<
            rkyv::rancor::Strategy<
                rkyv::validation::Validator<
                    rkyv::validation::archive::ArchiveValidator<'a>,
                    rkyv::validation::shared::SharedValidator,
                >,
                rkyv::rancor::Error,
            >,
        >,
{
    use rkyv::validation::{Validator, archive::ArchiveValidator, shared::SharedValidator};

    let mut validator = Validator::new(
        ArchiveValidator::with_max_depth(bytes, std::num::NonZeroUsize::new(bound)),
        SharedValidator::new(),
    );
    rkyv::api::access_with_context::<T, _, rkyv::rancor::Error>(bytes, &mut validator)
        .map_err(|e| ScxmlError::Archive(e.to_string()))
}

/// Subtrees the archive validator enters for one level of states: the vector
/// that holds the level (`Statechart::states` for the top level, a parent's
/// `children` below it).
#[cfg(feature = "rkyv")]
const ARCHIVE_SUBTREES_PER_STATE_LEVEL: usize = 1;

/// Subtrees the archive validator enters for one level of actions below a
/// top-level action, on the deepest path: an action in an `<elseif>` branch
/// of the `<if>` one level up, reached through that `<if>`'s `else_ifs`
/// vector and then the branch's `actions` vector. An `<if>`'s own `actions`,
/// its `else_actions` and a `<foreach>`'s `actions` take one.
#[cfg(feature = "rkyv")]
const ARCHIVE_SUBTREES_PER_ACTION_LEVEL: usize = 2;

/// Subtrees outside the two nestings on the deepest path, plus one for the
/// validator: the root; the innermost state's `transitions` vector or its
/// `invokes` vector (a transition holds its action list, an invocation its
/// `<finalize>` list); that top-level action list; a vector inside the
/// innermost action (an `<if>`'s `else_ifs`, a send's `params` or
/// `namelist`, a custom action's parameters) and the string in it. The
/// validator refuses when its remaining depth reaches zero, so the bound is
/// one more than the deepest path. Every other path is shallower: a state's
/// `on_entry`, `on_exit` and `initial_actions` are top-level action lists
/// themselves, and its `datamodel` items, its `donedata`, an invocation's
/// `<param>`s and content, the chart's data items and `script`, and the
/// `ValueOrExpr`, `ParamValue`, `Content` and `DoneData` fields, and the
/// extension data of the chart, a state and a transition, hold at most a
/// vector and a string.
#[cfg(feature = "rkyv")]
const ARCHIVE_SUBTREES_FIXED: usize = 6;

/// The subtree depth bound for [`from_archived_bytes`] under a state depth
/// limit of `state_depth` (the greatest depth kept, counted from 0).
#[cfg(feature = "rkyv")]
fn archive_depth_bound(state_depth: usize) -> usize {
    let state_levels = state_depth.saturating_add(1);
    state_levels
        .saturating_mul(ARCHIVE_SUBTREES_PER_STATE_LEVEL)
        .saturating_add(MAX_ACTION_DEPTH.saturating_mul(ARCHIVE_SUBTREES_PER_ACTION_LEVEL))
        .saturating_add(ARCHIVE_SUBTREES_FIXED)
}

/// The factor of [`Depth::CEILING`] at which the measurements of the
/// recursion that remains run: the variable `SCXML_CEILING_FACTOR`, 4 when it
/// is unset. A factor below 4, the margin the ceiling keeps, fails the test.
#[cfg(all(
    test,
    any(
        feature = "xml",
        feature = "json",
        feature = "xstate",
        feature = "rkyv"
    )
))]
pub(crate) fn ceiling_factor() -> usize {
    let factor = std::env::var("SCXML_CEILING_FACTOR").map_or(4, |text| {
        text.parse()
            .expect("SCXML_CEILING_FACTOR is a whole number")
    });
    assert!(factor >= 4, "SCXML_CEILING_FACTOR is {factor}, below 4");
    factor
}

/// The stack of the threads the ceiling is measured on: 2 MiB, the default
/// of a spawned thread.
#[cfg(all(
    test,
    any(
        feature = "xml",
        feature = "json",
        feature = "xstate",
        feature = "rkyv"
    )
))]
pub(crate) const CEILING_STACK: usize = 2 * 1024 * 1024;

#[cfg(all(test, feature = "rkyv"))]
mod tests {
    use crate::model::{Action, ActionKind, ElseIf, State, Statechart};
    use crate::{DEFAULT_MAX_DEPTH, Depth, MAX_ACTION_DEPTH};

    /// `MAX_ACTION_DEPTH` levels of `<if>`, each holding the next in an
    /// `<elseif>` branch, around a raise of `leaf`.
    fn else_if_tree(leaf: &str) -> Action {
        let mut action = Action::raise(leaf);
        for _ in 0..MAX_ACTION_DEPTH {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: Vec::new(),
                    else_ifs: vec![ElseIf {
                        cond: "d".into(),
                        actions: vec![action],
                    }],
                    else_actions: None,
                },
            };
        }
        action
    }

    /// States `s0` to `s{levels}`, each the child of the one before; the
    /// deepest and the one at `DEFAULT_MAX_DEPTH` hold an else-if tree in
    /// their entry actions. Built from the deepest state out.
    fn ceiling_chart(levels: usize) -> Statechart {
        let mut state = State::atomic(format!("s{levels}"));
        state.on_entry.push(else_if_tree("deepest"));
        for depth in (0..levels).rev() {
            let child = state.id.clone();
            let mut parent = State::compound(format!("s{depth}"), child, vec![state]);
            if depth == DEFAULT_MAX_DEPTH {
                parent.on_entry.push(else_if_tree("shallow"));
            }
            state = parent;
        }
        Statechart::new("s0", vec![state])
    }

    #[test]
    fn archiving_at_the_depth_ceiling_fits_a_small_stack() {
        let levels = super::ceiling_factor() * Depth::CEILING;
        let archived = std::thread::Builder::new()
            .stack_size(super::CEILING_STACK)
            .spawn(move || {
                let chart = ceiling_chart(levels);
                let bytes = rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(
                    &chart,
                    rkyv::util::AlignedVec::<16>::new(),
                )
                .map_err(|e| e.to_string())?;
                // The validator of `from_archived_bytes`, bounded for states
                // nested `levels` deep.
                let archive = super::access_archive(&bytes, levels).map_err(|e| e.to_string())?;
                let back = rkyv::deserialize::<Statechart, rkyv::rancor::Error>(archive)
                    .map_err(|e| e.to_string())?;
                Ok::<usize, String>(back.states.len())
            })
            .expect("a thread")
            .join()
            .expect("archiving returns on a 2 MiB stack");
        assert_eq!(archived, Ok(1));
    }
}
