//! The class's constructors, its checks and its exports, as native methods.

use std::cell::OnceCell;

use scxml::export::graph::{StateGraph, state_graph_with};
use scxml::interpret::Machine;
use scxml::sanitize::{check, check_draft};
use scxml::{
    ResolveLimits, ResolvedChart, Statechart, Warning, XmlOptions, parse_xml_with, resolve_with,
};

use crate::Chart;
use crate::limits::Limits;
use crate::payloads::{DifferencePayload, Failure, FlatChart, WarningPayload};

impl Chart {
    /// A chart read under `limits`, with what its reader warned of.
    fn read(chart: Statechart, warnings: Vec<Warning>, limits: Limits) -> Self {
        Self {
            chart,
            warnings,
            limits,
            machine: OnceCell::new(),
        }
    }

    /// Read SCXML XML under `limits` (JSON text of a `limits` object, `None`
    /// for the defaults).
    ///
    /// The reader applies every bound of the limits while it reads, refuses
    /// a DOCTYPE and the extension markup it neither reads nor keeps, and
    /// skips an element it does not read with a warning; then the draft
    /// check refuses a chart over the limits or with unsafe text. The chart
    /// need not be valid: [`validate`](Self::validate) lists its errors.
    ///
    /// # Errors
    ///
    /// The reader's or the draft check's refusal, or an invalid `limits`.
    pub fn from_xml(xml: &str, limits: Option<&str>) -> Result<Self, Failure> {
        let limits = Limits::read(limits)?;
        let parsed = parse_xml_with(xml, &XmlOptions::untrusted(limits.input.clone()))?;
        check_draft(&parsed.chart, &limits.input)?;
        Ok(Self::read(parsed.chart, parsed.warnings, limits))
    }

    /// Read chart JSON, as [`to_json`](Self::to_json) writes it, under
    /// `limits`.
    ///
    /// A text longer than the JSON byte bound (`maxJsonBytes`, 16 times
    /// `maxInputBytes` unless given) is refused before it is read; the
    /// reader then applies the depth limit (`maxDepth`), and the draft check
    /// the other limits. The chart need not be valid.
    ///
    /// # Errors
    ///
    /// The byte bound's, the reader's or the draft check's refusal, or an
    /// invalid `limits`.
    pub fn from_json(json: &str, limits: Option<&str>) -> Result<Self, Failure> {
        let limits = Limits::read(limits)?;
        let chart = scxml::parse_json_with(json, &limits.for_json())?;
        check_draft(&chart, &limits.input)?;
        Ok(Self::read(chart, Vec::new(), limits))
    }

    /// Read an XState v5 machine under `limits`: the JSON byte bound, the
    /// lenient XState reader under the depth limit (`maxDepth`), which lists
    /// the keys it dropped as warnings, and the draft check. The chart need
    /// not be valid.
    ///
    /// # Errors
    ///
    /// The byte bound's, the reader's or the draft check's refusal, or an
    /// invalid `limits`.
    #[cfg(feature = "xstate")]
    pub fn from_xstate(json: &str, limits: Option<&str>) -> Result<Self, Failure> {
        let limits = Limits::read(limits)?;
        let (chart, warnings) = scxml::xstate::parse_xstate_with(json, &limits.for_json())?;
        check_draft(&chart, &limits.input)?;
        Ok(Self::read(chart, warnings, limits))
    }

    /// Every error of an SCXML document: the bounded read of
    /// [`from_xml`](Self::from_xml) and then every validation error under
    /// the depth limit of `limits`, up to its bound on the steps through
    /// history defaults, or the read's refusal as the one entry.
    /// Empty for a valid document.
    ///
    /// # Errors
    ///
    /// An invalid `limits`; a document that does not read is an entry.
    pub fn validate_xml(xml: &str, limits: Option<&str>) -> Result<Vec<Failure>, Failure> {
        let limits = Limits::read(limits)?;
        let options = XmlOptions::untrusted(limits.input);
        Ok(match parse_xml_with(xml, &options) {
            Ok(_) => scxml::diagnose(xml, &options)
                .errors
                .iter()
                .map(|error| Failure::from(&error.item))
                .collect(),
            Err(error) => vec![Failure::from(error)],
        })
    }

    /// The chart.
    pub fn statechart(&self) -> &Statechart {
        &self.chart
    }

    /// What the reader noticed and did not refuse: the elements and
    /// attributes the XML reader skipped, or the keys the XState reader
    /// dropped. Empty for a chart read from chart JSON.
    pub fn warnings(&self) -> Vec<WarningPayload> {
        self.warnings.iter().map(WarningPayload::from).collect()
    }

    /// Every validation error of the chart under the depth limit it was
    /// read with, up to its bound on the steps through history defaults
    /// (`maxHistorySteps`), past which the list ends with that refusal, as
    /// [`validate_xml`](Self::validate_xml) does; empty when it is valid.
    pub fn validate(&self) -> Vec<Failure> {
        scxml::validate_all_within(&self.chart, &self.limits.input)
            .iter()
            .map(Failure::from)
            .collect()
    }

    /// The strict check of the untrusted entries under the chart's limits
    /// (limits, validation, identifiers, text): `None` when it passes,
    /// otherwise its refusal.
    pub fn check(&self) -> Option<Failure> {
        check(&self.chart, &self.limits.input)
            .err()
            .map(Failure::from)
    }

    /// The chart as chart JSON, which [`from_json`](Self::from_json) reads.
    ///
    /// # Errors
    ///
    /// The JSON writer's refusal.
    pub fn to_json(&self) -> Result<String, Failure> {
        Ok(scxml::export::json::to_json_string(&self.chart)?)
    }

    /// The chart as SCXML XML, written under the depth limit it was read
    /// with, so that [`from_xml`](Self::from_xml) reads it back under the
    /// same limits when the text is within their `maxInputBytes`, which
    /// `from_xml` applies before it reads.
    ///
    /// # Errors
    ///
    /// The XML writer's refusal.
    pub fn to_xml(&self) -> Result<String, Failure> {
        let max_depth = self.limits.input.max_depth();
        Ok(scxml::export::xml::to_xml_with(&self.chart, max_depth)?)
    }

    /// The chart as a DOT graph, with the compound and parallel states that
    /// `options` (JSON text of `{ "fold": [ids] }`, `None` for none) names
    /// drawn folded.
    ///
    /// # Errors
    ///
    /// An `options` that is not an object with an optional `fold` list of
    /// strings.
    pub fn to_dot(&self, options: Option<&str>) -> Result<String, Failure> {
        let options = dot_options(options)?;
        Ok(scxml::export::dot::to_dot_with(&self.chart, &options))
    }

    /// The chart as Mermaid `stateDiagram-v2` text.
    pub fn to_mermaid(&self) -> String {
        scxml::export::mermaid::to_mermaid(&self.chart)
    }

    /// The chart as an XState v5 machine, written under the depth limit it
    /// was read with, so that [`from_xstate`](Self::from_xstate) reads it
    /// back under the same limits when the text is within their
    /// `maxJsonBytes`, which `from_xstate` applies before it reads. A data
    /// value may nest `2 * maxDepth + 170` levels below the machine's
    /// `context` (210 under the default `maxDepth` of 20), the nesting
    /// `from_xstate` reads at that depth; a deeper one is refused.
    ///
    /// # Errors
    ///
    /// The XState writer's refusal.
    #[cfg(feature = "xstate")]
    pub fn to_xstate(&self) -> Result<String, Failure> {
        let max_depth = self.limits.input.max_depth();
        Ok(scxml::xstate::to_xstate_with(&self.chart, max_depth)?)
    }

    /// The chart's states and transitions as flat lists.
    pub fn flatten(&self) -> FlatChart {
        let (states, transitions) = scxml::flatten(&self.chart);
        FlatChart {
            states,
            transitions,
        }
    }

    /// The resolved chart in its JSON envelope, which
    /// `ResolvedChart::from_json` reads.
    ///
    /// # Errors
    ///
    /// The refusal of `resolve`, or of the envelope's writer.
    pub fn resolve(&self) -> Result<String, Failure> {
        Ok(self.machine()?.ir().to_json_string()?)
    }

    /// The resolved chart's fingerprint, as 64 lowercase hex digits.
    ///
    /// # Errors
    ///
    /// The refusal of `resolve`.
    pub fn fingerprint(&self) -> Result<String, Failure> {
        Ok(self.machine()?.ir().fingerprint().to_hex())
    }

    /// The differences from this chart to `other`.
    pub fn diff(&self, other: &Chart) -> Vec<DifferencePayload> {
        scxml::diff::diff(&self.chart, &other.chart)
            .iter()
            .map(DifferencePayload::from)
            .collect()
    }

    /// The structured state graph of the resolved chart: one node per state
    /// and one edge per transition, in the form of `STATE_GRAPH_SCHEMA`.
    ///
    /// # Errors
    ///
    /// The refusal of `resolve`, or of the graph's builder.
    pub fn to_graph(&self) -> Result<StateGraph, Failure> {
        Ok(state_graph_with(
            self.machine()?.ir(),
            &self.resolve_limits(),
        )?)
    }

    /// The limits of `resolve` and of the machine: the library's defaults
    /// with the depth limit the chart was read under.
    fn resolve_limits(&self) -> ResolveLimits {
        ResolveLimits::default().with_max_depth(self.limits.input.max_depth())
    }

    /// The machine over the resolved chart, built at the first call that
    /// needs it and kept.
    pub(crate) fn machine(&self) -> Result<&Machine<ResolvedChart>, Failure> {
        self.machine
            .get_or_init(|| {
                let limits = self.resolve_limits();
                let ir = resolve_with(&self.chart, &limits)?;
                Ok(Machine::try_new_with(ir, &limits)?)
            })
            .as_ref()
            .map_err(Clone::clone)
    }
}

/// The DOT options of an `options` argument given as JSON text.
fn dot_options(options: Option<&str>) -> Result<scxml::export::dot::DotOptions, Failure> {
    let Some(text) = options else {
        return Ok(scxml::export::dot::DotOptions::default());
    };
    let value: serde_json::Value =
        serde_json::from_str(text).map_err(|e| Failure::invalid(format!("options: {e}")))?;
    let map = match value {
        serde_json::Value::Null => return Ok(scxml::export::dot::DotOptions::default()),
        serde_json::Value::Object(map) => map,
        _ => return Err(Failure::invalid("options must be an object")),
    };
    let mut fold = Vec::new();
    for (key, value) in &map {
        if key != "fold" {
            return Err(Failure::invalid(format!(
                "options: unknown key '{key}'; the key is fold"
            )));
        }
        let serde_json::Value::Array(ids) = value else {
            return Err(Failure::invalid("options.fold must be a list of state ids"));
        };
        for id in ids {
            let Some(id) = id.as_str() else {
                return Err(Failure::invalid("options.fold must be a list of state ids"));
            };
            fold.push(id.to_owned());
        }
    }
    Ok(scxml::export::dot::DotOptions::folding(fold))
}
