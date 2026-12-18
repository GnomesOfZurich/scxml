#![warn(missing_docs)]
#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]

//! WebAssembly bindings for the scxml crate: one exported class, `Chart`.
//!
//! A chart is read once by a static constructor and then asked: `fromXml`,
//! `fromJson` and, with the `xstate` feature, `fromXstate` take the document
//! and an optional `limits` object; `toJson`, `toXml`, `toDot`, `toMermaid`,
//! `toXstate`, `flatten`, `resolve`, `fingerprint`, `diff` and `toGraph`
//! export it; `validate`, `check` and `warnings` report on it; `start`,
//! `step`, `events` and `fire` simulate it on the interpreter, the caller
//! keeping the configuration between calls. `Chart.validateXml` lists every
//! error of a document without keeping a chart.
//!
//! A constructor refuses only what is over a limit, holds unsafe text, or
//! does not read; it never asks for validity, so an editor can hold a draft
//! and `validate` lists its errors. `check` is the strict path: the checks
//! of the library's untrusted entries.
//!
//! Every refusal is thrown as a JavaScript `Error` whose `name` is
//! `ScxmlError`, whose `kind` names the error's variant (or `MissingArgument`
//! and `InvalidArgument`, the bindings' own), and whose `message` is its
//! text. A simulation call returns what the interpreter refuses in its
//! `error`, and throws only for an argument it cannot read.
//!
//! The declarations of every argument and result are `payloads.d.ts`, which
//! the build adds to the package's TypeScript. A chart whose actions raise
//! events below an `<if>` or a `<foreach>` is refused by the simulation as
//! `NeedsContent`: the class runs no step whose events only the caller can
//! see.
//!
//! Every method is a native Rust method of [`Chart`] that returns
//! `Result<T, Failure>`; the `#[wasm_bindgen]` methods only convert their
//! arguments and results. The npm package is built from this crate by
//! `scripts/build-wasm-package.sh` (`--with-xstate` adds the XState methods).

use std::cell::OnceCell;

use wasm_bindgen::prelude::*;

use scxml::interpret::Machine;
use scxml::{ResolvedChart, Statechart, Warning};

mod chart;
pub mod kinds;
pub mod limits;
pub mod payloads;
pub mod simulate;

pub use limits::Limits;
pub use payloads::Failure;

/// A chart read by one of the constructors: the chart, what its reader
/// warned of, the limits it was read under, and the interpreter's machine,
/// built at the first call that needs it.
#[wasm_bindgen]
pub struct Chart {
    chart: Statechart,
    warnings: Vec<Warning>,
    limits: Limits,
    machine: OnceCell<Result<Machine<ResolvedChart>, Failure>>,
}

// ── The declarations ─────────────────────────────────────────────────────────

#[wasm_bindgen(typescript_custom_section)]
const PAYLOADS: &str = include_str!("payloads.d.ts");

/// The declarations of the class's arguments and results, as the build
/// adds them to the package's TypeScript.
pub const DECLARATIONS: &str = include_str!("payloads.d.ts");

// ── What the wrappers call in JavaScript ─────────────────────────────────────

#[wasm_bindgen]
extern "C" {
    /// `JSON.parse`.
    #[wasm_bindgen(js_namespace = JSON, js_name = parse, catch)]
    fn json_parse(text: &str) -> Result<JsValue, JsValue>;

    /// `JSON.stringify`.
    #[wasm_bindgen(js_namespace = JSON, js_name = stringify, catch)]
    fn json_stringify(value: &JsValue) -> Result<JsValue, JsValue>;

    /// A JavaScript `Error`.
    #[wasm_bindgen(js_name = Error)]
    type ErrorObject;

    /// `new Error(message)`.
    #[wasm_bindgen(constructor, js_class = "Error")]
    fn new(message: &str) -> ErrorObject;

    /// The error's `name`.
    #[wasm_bindgen(method, setter, js_class = "Error")]
    fn set_name(this: &ErrorObject, name: &str);

    /// The error's `kind`.
    #[wasm_bindgen(method, setter, js_class = "Error")]
    fn set_kind(this: &ErrorObject, kind: &str);
}

/// The thrown form of a refusal: an `Error` named `ScxmlError` with its
/// `kind`.
fn throw(failure: Failure) -> JsValue {
    let error = ErrorObject::new(&failure.message);
    error.set_name("ScxmlError");
    error.set_kind(failure.kind);
    error.into()
}

/// An argument as JSON text: `None` for `undefined` and `null`.
fn text_of(name: &str, value: &JsValue) -> Result<Option<String>, JsValue> {
    if value.is_null_or_undefined() {
        return Ok(None);
    }
    let text = json_stringify(value)
        .ok()
        .and_then(|text| text.as_string())
        .ok_or_else(|| {
            throw(Failure::invalid(format!(
                "{name} cannot be written as JSON"
            )))
        })?;
    Ok(Some(text))
}

/// A result as a JavaScript value: its JSON, parsed.
fn value_of<T: serde::Serialize>(value: &T) -> Result<JsValue, JsValue> {
    let text = serde_json::to_string(value).map_err(|e| {
        throw(Failure::invalid(format!(
            "the result cannot be written: {e}"
        )))
    })?;
    json_parse(&text)
}

/// A body's result handed to JavaScript as a value, its refusal thrown.
fn hand<T: serde::Serialize>(result: Result<T, Failure>) -> Result<JsValue, JsValue> {
    value_of(&result.map_err(throw)?)
}

// ── The class in JavaScript ──────────────────────────────────────────────────

#[wasm_bindgen]
impl Chart {
    /// Read SCXML XML: see [`Chart::from_xml`].
    #[wasm_bindgen(js_name = fromXml)]
    pub fn from_xml_js(
        xml: &str,
        #[wasm_bindgen(unchecked_optional_param_type = "Limits")] limits: JsValue,
    ) -> Result<Chart, JsValue> {
        let limits = text_of("limits", &limits)?;
        Chart::from_xml(xml, limits.as_deref()).map_err(throw)
    }

    /// Read chart JSON: see [`Chart::from_json`].
    #[wasm_bindgen(js_name = fromJson)]
    pub fn from_json_js(
        #[wasm_bindgen(unchecked_param_type = "ChartJsonText")] json: &str,
        #[wasm_bindgen(unchecked_optional_param_type = "Limits")] limits: JsValue,
    ) -> Result<Chart, JsValue> {
        let limits = text_of("limits", &limits)?;
        Chart::from_json(json, limits.as_deref()).map_err(throw)
    }

    /// Read an XState v5 machine: see [`Chart::from_xstate`].
    #[cfg(feature = "xstate")]
    #[wasm_bindgen(js_name = fromXstate)]
    pub fn from_xstate_js(
        json: &str,
        #[wasm_bindgen(unchecked_optional_param_type = "Limits")] limits: JsValue,
    ) -> Result<Chart, JsValue> {
        let limits = text_of("limits", &limits)?;
        Chart::from_xstate(json, limits.as_deref()).map_err(throw)
    }

    /// Every error of an SCXML document: see [`Chart::validate_xml`].
    #[wasm_bindgen(js_name = validateXml, unchecked_return_type = "Refusal[]")]
    pub fn validate_xml_js(
        xml: &str,
        #[wasm_bindgen(unchecked_optional_param_type = "Limits")] limits: JsValue,
    ) -> Result<JsValue, JsValue> {
        let limits = text_of("limits", &limits)?;
        hand(Chart::validate_xml(xml, limits.as_deref()))
    }

    /// What the reader warned of: see [`Chart::warnings`].
    #[wasm_bindgen(js_name = warnings, unchecked_return_type = "ChartWarning[]")]
    pub fn warnings_js(&self) -> Result<JsValue, JsValue> {
        value_of(&self.warnings())
    }

    /// Every validation error: see [`Chart::validate`].
    #[wasm_bindgen(js_name = validate, unchecked_return_type = "Refusal[]")]
    pub fn validate_js(&self) -> Result<JsValue, JsValue> {
        value_of(&self.validate())
    }

    /// The strict check: see [`Chart::check`].
    #[wasm_bindgen(js_name = check, unchecked_return_type = "Refusal | null")]
    pub fn check_js(&self) -> Result<JsValue, JsValue> {
        value_of(&self.check())
    }

    /// The chart as chart JSON: see [`Chart::to_json`].
    #[wasm_bindgen(js_name = toJson, unchecked_return_type = "ChartJsonText")]
    pub fn to_json_js(&self) -> Result<String, JsValue> {
        self.to_json().map_err(throw)
    }

    /// The chart as SCXML XML: see [`Chart::to_xml`].
    #[wasm_bindgen(js_name = toXml)]
    pub fn to_xml_js(&self) -> Result<String, JsValue> {
        self.to_xml().map_err(throw)
    }

    /// The chart as DOT: see [`Chart::to_dot`].
    #[wasm_bindgen(js_name = toDot)]
    pub fn to_dot_js(
        &self,
        #[wasm_bindgen(unchecked_optional_param_type = "DotOptions")] options: JsValue,
    ) -> Result<String, JsValue> {
        let options = text_of("options", &options)?;
        self.to_dot(options.as_deref()).map_err(throw)
    }

    /// The chart as Mermaid: see [`Chart::to_mermaid`].
    #[wasm_bindgen(js_name = toMermaid)]
    pub fn to_mermaid_js(&self) -> String {
        self.to_mermaid()
    }

    /// The chart as an XState v5 machine: see [`Chart::to_xstate`].
    #[cfg(feature = "xstate")]
    #[wasm_bindgen(js_name = toXstate)]
    pub fn to_xstate_js(&self) -> Result<String, JsValue> {
        self.to_xstate().map_err(throw)
    }

    /// The flat lists: see [`Chart::flatten`].
    #[wasm_bindgen(js_name = flatten, unchecked_return_type = "FlatChart")]
    pub fn flatten_js(&self) -> Result<JsValue, JsValue> {
        value_of(&self.flatten())
    }

    /// The resolved chart's envelope: see [`Chart::resolve`].
    #[wasm_bindgen(js_name = resolve, unchecked_return_type = "IrJsonText")]
    pub fn resolve_js(&self) -> Result<String, JsValue> {
        self.resolve().map_err(throw)
    }

    /// The resolved chart's fingerprint: see [`Chart::fingerprint`].
    #[wasm_bindgen(js_name = fingerprint)]
    pub fn fingerprint_js(&self) -> Result<String, JsValue> {
        Chart::fingerprint(self).map_err(throw)
    }

    /// The differences to `other`: see [`Chart::diff`].
    #[wasm_bindgen(js_name = diff, unchecked_return_type = "Difference[]")]
    pub fn diff_js(&self, other: &Chart) -> Result<JsValue, JsValue> {
        value_of(&self.diff(other))
    }

    /// The structured state graph: see [`Chart::to_graph`].
    #[wasm_bindgen(js_name = toGraph, unchecked_return_type = "StateGraph")]
    pub fn to_graph_js(&self) -> Result<JsValue, JsValue> {
        hand(self.to_graph())
    }

    /// Enter the chart: see [`Chart::start`].
    #[wasm_bindgen(js_name = start, unchecked_return_type = "Step")]
    pub fn start_js(
        &self,
        #[wasm_bindgen(unchecked_param_type = "Guards | null | undefined")] guards: JsValue,
        #[wasm_bindgen(unchecked_param_type = "Quorum")] quorum: JsValue,
    ) -> Result<JsValue, JsValue> {
        let guards = text_of("guards", &guards)?;
        let quorum = text_of("quorum", &quorum)?;
        hand(self.start(guards.as_deref(), quorum.as_deref()))
    }

    /// Take an event: see [`Chart::step`].
    #[wasm_bindgen(js_name = step, unchecked_return_type = "Step")]
    pub fn step_js(
        &self,
        #[wasm_bindgen(unchecked_param_type = "Configuration")] configuration: JsValue,
        event: &str,
        #[wasm_bindgen(unchecked_param_type = "Guards | null | undefined")] guards: JsValue,
        #[wasm_bindgen(unchecked_param_type = "Quorum")] quorum: JsValue,
    ) -> Result<JsValue, JsValue> {
        let configuration = required("configuration", &configuration)?;
        let guards = text_of("guards", &guards)?;
        let quorum = text_of("quorum", &quorum)?;
        hand(self.step(&configuration, event, guards.as_deref(), quorum.as_deref()))
    }

    /// Fire one transition: see [`Chart::fire`].
    #[wasm_bindgen(js_name = fire, unchecked_return_type = "Step")]
    pub fn fire_js(
        &self,
        #[wasm_bindgen(unchecked_param_type = "Configuration")] configuration: JsValue,
        transition: u32,
        #[wasm_bindgen(unchecked_param_type = "Guards | null | undefined")] guards: JsValue,
        #[wasm_bindgen(unchecked_param_type = "Quorum")] quorum: JsValue,
    ) -> Result<JsValue, JsValue> {
        let configuration = required("configuration", &configuration)?;
        let guards = text_of("guards", &guards)?;
        let quorum = text_of("quorum", &quorum)?;
        hand(self.fire(
            &configuration,
            transition,
            guards.as_deref(),
            quorum.as_deref(),
        ))
    }

    /// The rows the active states would try: see [`Chart::events`].
    #[wasm_bindgen(js_name = events, unchecked_return_type = "Events")]
    pub fn events_js(
        &self,
        #[wasm_bindgen(unchecked_param_type = "Configuration")] configuration: JsValue,
        #[wasm_bindgen(unchecked_param_type = "Guards | null | undefined")] guards: JsValue,
        #[wasm_bindgen(unchecked_param_type = "Quorum")] quorum: JsValue,
    ) -> Result<JsValue, JsValue> {
        let configuration = required("configuration", &configuration)?;
        let guards = text_of("guards", &guards)?;
        let quorum = text_of("quorum", &quorum)?;
        hand(self.events(&configuration, guards.as_deref(), quorum.as_deref()))
    }
}

/// An argument that must be given, as JSON text.
fn required(name: &str, value: &JsValue) -> Result<String, JsValue> {
    text_of(name, value)?.ok_or_else(|| throw(Failure::missing(name)))
}
