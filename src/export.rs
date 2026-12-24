//! Export statecharts to DOT, Mermaid, XML and JSON, and a resolved chart
//! as a graph of states and transitions.

/// Graphviz DOT export.
pub mod dot;
pub mod graph;
/// JSON export via serde.
#[cfg(feature = "json")]
pub mod json;
/// Mermaid stateDiagram-v2 export.
pub mod mermaid;
/// W3C SCXML XML export.
#[cfg(feature = "xml")]
pub mod xml;

/// Adapter that wraps an `io::Write` sink so it can be used with the `write_*`
/// export functions (which require `fmt::Write`).
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::export::{IoAdapter, dot::write_dot};
/// use scxml::parse_xml;
///
/// let chart = parse_xml(r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b"/></state>
///         <final id="b"/>
///     </scxml>
/// "#).unwrap();
///
/// // Any `io::Write`: a file, a socket, or bytes in memory.
/// let mut out: Vec<u8> = Vec::new();
/// write_dot(&chart, &mut IoAdapter::new(&mut out)).unwrap();
/// assert!(out.starts_with(b"digraph"));
/// # }
/// ```
pub struct IoAdapter<W> {
    inner: W,
    error: Option<std::io::Error>,
}

impl<W: std::io::Write> IoAdapter<W> {
    /// Wrap an `io::Write` sink for use with `fmt::Write`-based exporters.
    pub fn new(inner: W) -> Self {
        Self { inner, error: None }
    }

    /// Consume the adapter and return any `io::Error` that occurred.
    /// `fmt::Write` can only signal `fmt::Error` (no detail), so the
    /// real I/O error is captured here for the caller to inspect.
    pub fn into_io_result(self) -> std::io::Result<()> {
        match self.error {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
}

impl<W: std::io::Write> std::fmt::Write for IoAdapter<W> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.inner.write_all(s.as_bytes()).map_err(|e| {
            self.error = Some(e);
            std::fmt::Error
        })
    }
}

/// The deepest level the writers indent in full, at two spaces a level. A
/// state at `Depth::CEILING`, the deepest one the XML writer writes at any
/// depth limit, stands at level `Depth::CEILING + 1`. The XML writer writes
/// the actions of the `<finalize>` of its invocations from three levels
/// deeper (its entry, exit and transition actions from two), one level more
/// for each of the `MAX_ACTION_DEPTH` levels of nesting the XML reader
/// reads, and the parameters of a custom action or a send one level below
/// the action. A deeper line is indented as this level, so the text written
/// grows linearly with the nesting: only the DOT and Mermaid drawings of a
/// chart deeper than `Depth::CEILING`, which every level of states draws,
/// hold such lines.
const MAX_INDENT: usize = crate::Depth::CEILING + crate::MAX_ACTION_DEPTH + 5;

/// The rule both writers apply to a name every reader of the crate reads
/// without the XML white space at its ends (space, tab, line feed, carriage
/// return): the chart's name, the name of a param, a custom action's name
/// and the names of its params. SCXML types the names of `<scxml>` and of
/// `<param>` as `NMTOKEN`, whose white space is collapsed, and the readers
/// read the extension's names alike, so such a name would read back as
/// another one and is refused as
/// [`TextFault::WhiteSpaceAtEnd`](crate::error::TextFault::WhiteSpaceAtEnd), at `state`
/// (`None` for the chart) and `transition`. A name with white space inside,
/// and an empty name, read back as written and are not refused.
#[cfg(any(feature = "xml", feature = "json"))]
pub(crate) fn padded_name(
    context: crate::error::Field,
    name: &str,
    state: Option<&str>,
    transition: Option<usize>,
) -> crate::error::Result<()> {
    if name.trim_matches(crate::model::is_xml_space).len() == name.len() {
        return Ok(());
    }
    Err(crate::error::ScxmlError::UnsafeText {
        context,
        state: state.map(str::to_string),
        transition,
        text: name.to_string(),
        fault: crate::error::TextFault::WhiteSpaceAtEnd,
    })
}

/// The indentation of every level up to `MAX_INDENT`, as slices of one string
/// of spaces, so that no line allocates its own.
struct IndentCache {
    spaces: String,
}

impl IndentCache {
    fn new() -> Self {
        Self {
            spaces: "  ".repeat(MAX_INDENT),
        }
    }

    /// Two spaces for each of `depth` levels, or for `MAX_INDENT` levels when
    /// `depth` is deeper.
    fn get(&self, depth: usize) -> &str {
        &self.spaces[..2 * depth.min(MAX_INDENT)]
    }
}

/// The states a drawing shows, entered and left in document order: every
/// state at every depth but the children of a state that is neither
/// compound nor parallel, with their subtrees. The walk is the chart's
/// [`walk`](crate::model::Statechart::walk), so it keeps its own stack.
fn drawn_walk(chart: &crate::model::Statechart) -> impl Iterator<Item = crate::model::Visit<'_>> {
    use crate::model::Visit;
    // The depth of the state whose subtree is left out, while the walk is
    // inside it.
    let mut hidden: Option<usize> = None;
    chart.walk().filter(move |visit| match *visit {
        Visit::Enter { parent, depth, .. } => {
            if hidden.is_some() {
                false
            } else if parent.is_some_and(|p| !p.is_composite()) {
                hidden = Some(depth);
                false
            } else {
                true
            }
        }
        Visit::Leave { depth, .. } => match hidden {
            Some(at) => {
                if at == depth {
                    hidden = None;
                }
                false
            }
            None => true,
        },
    })
}

/// Where each state a drawing shows lies in the walk: the pre-order
/// position of the first drawn state with each id, and for each drawn
/// compound or parallel state, by its position, the position of its last
/// drawn descendant. Whether a state lies inside another is then a lookup
/// and two comparisons, whatever the depth.
struct Spans<'a> {
    /// The position of the first drawn state with each id.
    position: std::collections::HashMap<&'a str, usize>,
    /// The position of the last drawn descendant of each drawn compound or
    /// parallel state, by the position of that state.
    span: std::collections::HashMap<usize, usize>,
}

impl<'a> Spans<'a> {
    fn new() -> Self {
        Self {
            position: std::collections::HashMap::new(),
            span: std::collections::HashMap::new(),
        }
    }

    /// Record a drawn state as the walk enters it.
    fn enter(&mut self, id: &'a str, index: usize) {
        self.position.entry(id).or_insert(index);
    }

    /// Record a drawn compound or parallel state as the walk leaves it, at
    /// its position, with the position of the last drawn state entered
    /// before.
    fn leave(&mut self, index: usize, last: usize) {
        self.span.insert(index, last);
    }

    /// The position of the first drawn state named `name`.
    fn first(&self, name: &str) -> Option<usize> {
        self.position.get(name).copied()
    }

    /// Whether the drawn state at `at` lies strictly inside the drawn state
    /// at `holder`.
    fn holds(&self, holder: usize, at: usize) -> bool {
        // One lookup, counted as one step.
        note_inside(1);
        self.span
            .get(&holder)
            .is_some_and(|&end| holder < at && at <= end)
    }
}

/// Count the inside questions and the steps taken to answer them in unit
/// tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_inside(_: u64) {}

#[cfg(test)]
thread_local! {
    /// The inside questions asked on this thread, and the steps taken to
    /// answer them.
    static INSIDE: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
fn note_inside(steps: u64) {
    INSIDE.with(|v| {
        let (questions, taken) = v.get();
        v.set((questions + 1, taken + steps));
    });
}

/// The inside questions asked and the steps taken since the last call, on
/// this thread.
#[cfg(test)]
fn take_inside_counts() -> (u64, u64) {
    INSIDE.with(|v| v.replace((0, 0)))
}
