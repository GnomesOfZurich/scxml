//! Where the parts of a chart read from XML stand in the source.

use std::collections::{HashMap, VecDeque};
use std::ops::Range;

use compact_str::CompactString;

use crate::error::{Field, IdKind, ScxmlError, Warning};
use crate::model::{is_xml_space, xml_tokens};
use crate::parse::xml_syntax::{Replacement, resolve_reference};
use crate::resolve::{StateId, TransitionId};

/// A point in an XML source: a byte offset with its line and column.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Position {
    /// The byte offset, counted from 0.
    pub offset: usize,
    /// The line, counted from 1.
    pub line: usize,
    /// The column in characters, counted from 1.
    pub column: usize,
}

impl Position {
    /// The start of a source.
    pub(crate) const START: Self = Self {
        offset: 0,
        line: 1,
        column: 1,
    };

    /// The position after `bytes`, which follow this one in the source.
    pub(crate) fn after(mut self, bytes: &[u8]) -> Self {
        for byte in bytes {
            note_cursor_byte();
            if *byte == b'\n' {
                self.line += 1;
                self.column = 1;
            } else if (*byte & 0xC0) != 0x80 {
                self.column += 1;
            }
        }
        self.offset += bytes.len();
        self
    }
}

/// A range of an XML source: where it starts, as a byte offset, a line and
/// a column, and where it ends, one past its last byte.
///
/// The span of an element is that of its start tag, from its `<` past its
/// `>`, unless the method that returns it says otherwise.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    /// The byte offset of the first byte, counted from 0.
    pub offset: usize,
    /// The line of the first byte, counted from 1.
    pub line: usize,
    /// The column of the first byte in characters, counted from 1.
    pub column: usize,
    /// The position one past the last byte.
    pub end: Position,
}

impl Span {
    /// The range from `start` to `end`.
    pub(crate) fn between(start: Position, end: Position) -> Self {
        Self {
            offset: start.offset,
            line: start.line,
            column: start.column,
            end,
        }
    }

    /// The span of the bytes `at` of `src`, counted from its start.
    pub(crate) fn of(src: &str, at: Range<usize>) -> Self {
        let bytes = src.as_bytes();
        let before = bytes.get(..at.start).unwrap_or(bytes);
        let start = Position::START.after(before);
        let end = start.after(bytes.get(start.offset..at.end).unwrap_or_default());
        Self::between(start, end)
    }

    /// The position of the first byte.
    pub fn start(&self) -> Position {
        Position {
            offset: self.offset,
            line: self.line,
            column: self.column,
        }
    }

    /// The range in bytes, which slices the source.
    pub fn range(&self) -> Range<usize> {
        self.offset..self.end.offset
    }
}

/// A finding with the range of the source it is about.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Located<T> {
    /// The finding: an error or a warning.
    pub item: T,
    /// The range it is about.
    pub span: Span,
}

/// An id a chart writes to name a state: in an `initial`, or as a target of
/// a transition, that of an `<initial>` and a history state's default among
/// them. [`SpanTable::references`] lists them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct IdReference<'t> {
    /// The id, its references to characters replaced.
    pub id: &'t str,
    /// The range of the id as written.
    pub span: Span,
    /// The state that writes it, `None` for the chart's `initial`.
    pub state: Option<StateId>,
}

/// Where the parts of a chart stand in the XML source it was read from,
/// kept beside the chart and out of it, so equality, serde, the archive and
/// the fingerprint of the chart do not see it.
///
/// It is keyed as the resolved chart keys: a state by its position in a
/// depth-first pre-order walk ([`StateId`]); a transition by its row
/// ([`TransitionId`]): the transitions in document order, where the
/// transition of a history state is no row but its default
/// ([`SpanTable::history_default`]); an action by its
/// state and its position in the pre-order of that state's action lists,
/// taken in this order: entry actions, initial content, exit actions, the
/// actions of each transition, the finalize actions of each invocation.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SpanTable {
    /// Every element the reader read as the vocabulary, in document order.
    elements: Vec<Element>,
    /// The attributes of the elements, one element's after another's.
    attributes: Vec<AttributeSpan>,
    /// The words of the attributes that hold a list of ids or of event
    /// descriptors, one attribute's after another's.
    words: Vec<Word>,
    /// The names and values of the attributes as the reader read them, one
    /// after another in one block, which the attributes and words slice.
    texts: String,
    /// The elements of each state, the state's own element first and the
    /// states inside it left out, one state's after another's in pre-order;
    /// the chart's come last.
    owned: Vec<usize>,
    /// Per state, then for the chart: where its elements start in `owned`.
    owned_first: Vec<usize>,
    chart: Option<usize>,
    /// The element of each state.
    states: Vec<usize>,
    /// The position of each state's parent.
    parents: Vec<Option<usize>>,
    ids: HashMap<CompactString, StateId>,
    /// Per state: where its rows start in `row_ids` and how many it has,
    /// none for a history state.
    rows: Vec<(usize, usize)>,
    /// The row of each transition, the states' in pre-order, each state's in
    /// the order written.
    row_ids: Vec<TransitionId>,
    /// The element of each row.
    transitions: Vec<usize>,
    history_defaults: HashMap<usize, usize>,
    /// The elements of each state's actions.
    actions: Vec<Vec<usize>>,
    /// The range of each warning of the reader.
    warnings: Vec<Span>,
}

/// An element the reader read.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Element {
    /// Its name in the vocabulary, empty for an element that is not in it.
    name: &'static str,
    start: Position,
    /// The end of its start tag.
    tag_end: Position,
    /// The end of its end tag, or of the start tag of an empty element.
    end: Position,
    /// The state it stands in, or is.
    state: Option<usize>,
    /// The transition of that state it stands in, or is.
    transition: Option<usize>,
    /// Where its attributes start, and how many it has.
    attributes: (usize, usize),
}

/// An attribute the reader read.
#[derive(Debug, Clone, PartialEq, Eq)]
struct AttributeSpan {
    /// Whether it is in the extension namespace.
    ext: bool,
    /// The bounds in `texts` of its local name, and of its value as the
    /// reader reads it.
    local: (usize, usize),
    value: (usize, usize),
    /// The range of its name.
    name: Span,
    /// The range of its value, the quotes left out.
    written: Span,
    /// Where its words start, and how many it has.
    words: (usize, usize),
}

impl AttributeSpan {
    /// The range a fault in the value points at: the value, or the whole
    /// attribute when the value is empty.
    fn at_fault(&self) -> Span {
        if self.written.range().is_empty() {
            return self.whole();
        }
        self.written
    }

    /// The range from the name past the closing quote.
    fn whole(&self) -> Span {
        let close = self.written.end;
        Span::between(
            self.name.start(),
            Position {
                offset: close.offset + 1,
                line: close.line,
                column: close.column + 1,
            },
        )
    }
}

/// One word of a list.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Word {
    /// Its bounds in `texts`.
    text: (usize, usize),
    span: Span,
}

/// The elements an error can be about, by the names of the vocabulary, and
/// the attribute that holds the text at fault.
type Holder = (&'static [&'static str], &'static str);

/// Where the text of `field` is written: `None` for a field that is the
/// content of an element, with the names of that element.
fn holder(field: Field) -> std::result::Result<Holder, &'static [&'static str]> {
    use Field as F;
    Ok(match field {
        F::ChartInitial => (&["scxml"], "initial"),
        F::ChartName => (&["scxml"], "name"),
        F::ChartVersion => (&["scxml"], "version"),
        F::ChartDatamodel => (&["scxml"], "datamodel"),
        F::DataId => (&["data"], "id"),
        F::DataExpr => (&["data"], "expr"),
        F::DataSrc => (&["data"], "src"),
        F::StateId => (&["state", "parallel", "final", "history"], "id"),
        F::StateInitial => (&["state", "transition"], "initial"),
        F::TransitionEvent => (&["transition"], "event"),
        F::TransitionCond => (&["transition"], "cond"),
        F::TransitionTarget => (&["transition"], "target"),
        F::TransitionDelay => (&["transition"], "delay"),
        F::RaiseEvent => (&["raise"], "event"),
        F::SendEvent => (&["send"], "event"),
        F::SendEventExpr => (&["send"], "eventexpr"),
        F::SendId => (&["send"], "id"),
        F::SendIdLocation => (&["send"], "idlocation"),
        F::SendTarget => (&["send"], "target"),
        F::SendTargetExpr => (&["send"], "targetexpr"),
        F::SendDelay => (&["send"], "delay"),
        F::SendDelayExpr => (&["send"], "delayexpr"),
        F::SendType => (&["send"], "type"),
        F::SendTypeExpr => (&["send"], "typeexpr"),
        F::SendNamelist => (&["send"], "namelist"),
        F::ParamName => (&["param"], "name"),
        F::ParamExpr => (&["param"], "expr"),
        F::ParamLocation => (&["param"], "location"),
        F::AssignLocation => (&["assign"], "location"),
        F::AssignExpr => (&["assign"], "expr"),
        F::LogLabel => (&["log"], "label"),
        F::LogExpr => (&["log"], "expr"),
        F::CancelSendId => (&["cancel"], "sendid"),
        F::CancelSendIdExpr => (&["cancel"], "sendidexpr"),
        F::IfCond => (&["if", "elseif"], "cond"),
        F::ForeachArray => (&["foreach"], "array"),
        F::ForeachItem => (&["foreach"], "item"),
        F::ForeachIndex => (&["foreach"], "index"),
        F::InvokeId => (&["invoke"], "id"),
        F::InvokeIdLocation => (&["invoke"], "idlocation"),
        F::InvokeType => (&["invoke"], "type"),
        F::InvokeTypeExpr => (&["invoke"], "typeexpr"),
        F::InvokeSrc => (&["invoke"], "src"),
        F::InvokeSrcExpr => (&["invoke"], "srcexpr"),
        F::InvokeNamelist => (&["invoke"], "namelist"),
        F::SendContentExpr | F::InvokeContentExpr | F::DoneDataContentExpr => {
            (&["content"], "expr")
        }
        F::CustomActionName => (&["gnomes:action"], "name"),
        F::CustomActionParamName => (&["gnomes:param"], "name"),
        F::CustomActionParamValue => (&["gnomes:param"], "value"),
        F::ChartXmlns => return Err(&["scxml"]),
        F::DataContent => return Err(&["data"]),
        F::AssignContent => return Err(&["assign"]),
        F::ScriptContent => return Err(&["script"]),
        F::SendContent | F::InvokeContent | F::DoneDataContent => return Err(&["content"]),
        F::ExtensionName | F::ExtensionValue => return Err(&[]),
    })
}

/// The part of a chart an error is about, as the rule that found it names
/// it: the state's position, exact where two states share an id, and the
/// place among findings that are equal to one another.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Place {
    pub(crate) state: Option<usize>,
    pub(crate) repeat: usize,
}

impl SpanTable {
    /// The span of the document element.
    pub fn chart(&self) -> Option<Span> {
        self.tag(self.chart?)
    }

    /// The span of the state at pre-order position `id`: its start tag.
    pub fn state(&self, id: StateId) -> Option<Span> {
        self.tag(*self.states.get(id.index())?)
    }

    /// The range of the whole element of the state at pre-order position
    /// `id`, its end tag included.
    pub fn state_element(&self, id: StateId) -> Option<Span> {
        let element = self.elements.get(*self.states.get(id.index())?)?;
        Some(Span::between(element.start, element.end))
    }

    /// The innermost state whose element holds the byte at `offset`, by its
    /// pre-order position; `None` for a place in no state. The state of a
    /// finding is that of the start of its span.
    pub fn state_at(&self, offset: usize) -> Option<StateId> {
        let element = |state: usize| self.elements.get(*self.states.get(state)?);
        // The last state that starts at or before the place, or the nearest
        // state around it that has not ended there.
        let started = self.states.partition_point(|&element| {
            let element = self.elements.get(element);
            element.is_some_and(|element| element.start.offset <= offset)
        });
        let mut at = started.checked_sub(1);
        while let Some(state) = at {
            if element(state)?.end.offset > offset {
                return Some(position(state));
            }
            at = *self.parents.get(state)?;
        }
        None
    }

    /// The range of the id of the state at pre-order position `id` as
    /// written, the white space around it left out; `None` for a state
    /// written without one.
    pub fn state_name(&self, id: StateId) -> Option<Span> {
        self.word_of(self.attribute(*self.states.get(id.index())?, "id")?)
    }

    /// Every id the chart writes to name a state, in document order.
    pub fn references(&self) -> impl Iterator<Item = IdReference<'_>> {
        self.elements.iter().flat_map(move |element| {
            let name = match element.name {
                "scxml" | "state" => "initial",
                "transition" => "target",
                _ => "",
            };
            self.words_of(element, name).map(|word| IdReference {
                id: self.text(word.text),
                span: word.span,
                state: element.state.map(position),
            })
        })
    }

    /// Every event descriptor of a transition's `event` as written, in
    /// document order, with its range.
    pub fn event_descriptors(&self) -> impl Iterator<Item = (&str, Span)> {
        self.elements
            .iter()
            .filter(|element| element.name == "transition")
            .flat_map(move |element| self.words_of(element, "event"))
            .map(|word| (self.text(word.text), word.span))
    }

    /// The range of the warning at `index` in [`ParsedXml::warnings`]: the
    /// start tag of a skipped element, or the skipped attribute.
    ///
    /// [`ParsedXml::warnings`]: crate::parse::xml::ParsedXml::warnings
    pub fn warning(&self, index: usize) -> Option<Span> {
        self.warnings.get(index).copied()
    }

    /// The pre-order position of the first state with the id `id`.
    pub fn state_id(&self, id: &str) -> Option<StateId> {
        self.ids.get(id).copied()
    }

    /// The span of the transition of row `id`.
    pub fn transition(&self, id: TransitionId) -> Option<Span> {
        self.tag(*self.transitions.get(id.index())?)
    }

    /// The row of the `index`-th transition of the state `state`, `None`
    /// past its transitions and for a history state, whose transition is no
    /// row.
    pub fn transition_of(&self, state: StateId, index: usize) -> Option<TransitionId> {
        let (first, count) = *self.rows.get(state.index())?;
        if index >= count {
            return None;
        }
        self.row_ids.get(first + index).copied()
    }

    /// The span of the default transition of the history state `state`.
    pub fn history_default(&self, state: StateId) -> Option<Span> {
        self.tag(*self.history_defaults.get(&state.index())?)
    }

    /// The span of the action at position `index` in the pre-order of the
    /// action lists of the state `state`.
    pub fn action(&self, state: StateId, index: usize) -> Option<Span> {
        self.tag(*self.actions.get(state.index())?.get(index)?)
    }

    /// The range an error of a chart read from this source points at: the
    /// id, the event, the delay or the other text at fault, as written; the
    /// whole attribute when that text is empty; and the start tag of the
    /// state, the transition or the element the error names when it is about
    /// no attribute. An error of the whole chart, `LimitExceeded` and
    /// `ErrorsOmitted` among them, points at the document element.
    ///
    /// It is found from what the error names, so a state named by id is the
    /// first state with that id, and of two equal errors both point at the
    /// first; [`diagnose`](crate::validate::diagnose) gives each its own
    /// range. `None` for an error that is not about a chart read from XML:
    /// a refusal of a reader, whose range
    /// [`parse_xml_located`](crate::parse::xml::parse_xml_located) gives, of
    /// a writer, of a resolved chart or of a simulation's step.
    pub fn span_of(&self, error: &ScxmlError) -> Option<Span> {
        self.locate(error, Place::default())
    }

    /// The range a warning of [`warnings`](crate::validate::warnings) points
    /// at, found as [`Self::span_of`] finds an error's: the event attribute
    /// of a transition, the element that raises an event, or the history
    /// state. `None` for a warning of a reader; [`Self::warning`] gives the
    /// XML reader's.
    pub fn span_of_warning(&self, warning: &Warning) -> Option<Span> {
        let state = match warning {
            Warning::SeveralEventDescriptors { state, .. }
            | Warning::EventPrefixOverlap { state, .. }
            | Warning::NestedRaise { state, .. }
            | Warning::HistoryWithoutDefault(state) => state,
            Warning::SkippedElement { .. }
            | Warning::SkippedAttribute { .. }
            | Warning::DroppedKey { .. }
            | Warning::RedundantTarget { .. } => return None,
        };
        self.warning_places(self.state_id(state)?.index())
            .next(warning)
    }

    /// Where the warnings about the state `state` point, found in one pass
    /// over its elements, however many the warnings are.
    pub(crate) fn warning_places(&self, state: usize) -> WarningPlaces<'_> {
        let mut places = WarningPlaces {
            table: self,
            state,
            transitions: Vec::new(),
            nested: HashMap::new(),
        };
        // The ends of the open `<if>` and `<foreach>` elements.
        let mut open: Vec<usize> = Vec::new();
        for element in self.owned_by(Some(state)) {
            while open.last().is_some_and(|&end| end <= element.start.offset) {
                open.pop();
            }
            match element.name {
                "transition" if element.transition == Some(places.transitions.len()) => {
                    places.transitions.push(element);
                }
                "if" | "foreach" => open.push(element.end.offset),
                "raise" | "send" if !open.is_empty() && self.raises(element) => {
                    let nested = places.nested.entry(element.transition).or_default();
                    nested.push_back(tag_of(element));
                }
                _ => {}
            }
        }
        places
    }

    /// Whether `element`, a `<raise>` or a `<send>`, raises an internal event.
    fn raises(&self, element: &Element) -> bool {
        element.name == "raise"
            || self
                .attributes_of(element)
                .any(|a| self.named(a, "target") && self.text(a.value) == "#_internal")
    }

    /// [`Self::span_of`] for the error of `place`.
    pub(crate) fn locate(&self, error: &ScxmlError, place: Place) -> Option<Span> {
        use ScxmlError as E;
        match error {
            E::UnknownTarget {
                state,
                transition,
                target,
            }
            | E::InternalTargetNotDescendant {
                state,
                transition,
                target,
            } => self.target(self.place(state, place)?, *transition, target, place.repeat),
            E::IllegalTargetSet {
                state,
                transition,
                second,
                ..
            } => self.target(self.place(state, place)?, *transition, second, 0),
            E::HistoryTargetOutsideParent { state, target } => {
                self.target(self.place(state, place)?, 0, target, place.repeat)
            }
            E::EmptyEventDescriptor {
                state, transition, ..
            }
            | E::ConflictingTransitions {
                state, transition, ..
            } => self.transition_part(self.place(state, place)?, *transition, "event"),
            E::ZeroQuorum { state, transition } => {
                self.transition_part(self.place(state, place)?, *transition, "quorum")
            }
            E::InvalidDelay {
                state,
                transition,
                delay,
            } => {
                let state = self.place(state, place)?;
                self.texts(Some(state), *transition, &["transition", "send"], "delay")
                    .filter(|a| self.text(a.value) == delay)
                    .nth(place.repeat)
                    .map(AttributeSpan::at_fault)
                    .or_else(|| self.transition_or_state(state, *transition))
            }
            E::BlankIfCondition { state, transition } => {
                let state = self.place(state, place)?;
                self.texts(Some(state), *transition, &["if", "elseif"], "cond")
                    .filter(|a| self.text(a.value).trim().is_empty())
                    .nth(place.repeat)
                    .map(AttributeSpan::at_fault)
                    .or_else(|| self.transition_or_state(state, *transition))
            }
            E::DuplicateId {
                kind,
                state,
                transition,
                id,
            } => self.repeated_id(*kind, state.as_deref(), *transition, id, place),
            E::UnsafeIdentifier {
                context,
                state,
                transition,
                id: text,
                ..
            }
            | E::UnsafeText {
                context,
                state,
                transition,
                text,
                ..
            } => self.field(*context, state.as_deref(), *transition, text, place),
            E::XStateMismatch {
                state: Some(state),
                transition,
                ..
            } => self.transition_or_state(self.place(state, place)?, *transition),
            E::UnknownInitial { state, initial } | E::InitialNotDescendant { state, initial } => {
                self.initial(Some(self.place(state, place)?), initial, place.repeat)
            }
            E::IllegalInitialSet {
                state: Some(state),
                second,
                ..
            } => self.initial(Some(self.place(state, place)?), second, 0),
            E::IllegalInitialSet {
                state: None,
                second,
                ..
            } => self.initial(None, second, 0),
            E::InvalidInitial(id) => self.initial(None, id, place.repeat),
            E::InitialNotAllowed(state) => {
                let state = self.place(state, place)?;
                self.texts(
                    Some(state),
                    None,
                    &["state", "parallel", "final"],
                    "initial",
                )
                .map(AttributeSpan::at_fault)
                .next()
                .or_else(|| self.child(state, "initial"))
                .or_else(|| self.state(position(state)))
            }
            E::ContentNotAllowed { state, element } => {
                let state = self.place(state, place)?;
                self.child(state, element)
                    .or_else(|| self.state(position(state)))
            }
            E::FinalHasTransitions(state) => {
                self.transition_or_state(self.place(state, place)?, Some(0))
            }
            E::HistorySeveralTransitions(state) => {
                self.transition_or_state(self.place(state, place)?, Some(1))
            }
            E::HistoryTransitionConditional(state) => {
                let state = self.place(state, place)?;
                self.texts(Some(state), Some(0), &["transition"], "event")
                    .chain(self.texts(Some(state), Some(0), &["transition"], "cond"))
                    .map(AttributeSpan::at_fault)
                    .next()
                    .or_else(|| self.transition_or_state(state, Some(0)))
            }
            E::HistoryTransitionWithoutTarget(state) | E::HistoryDefaultCycle(state) => {
                self.transition_part(self.place(state, place)?, 0, "target")
            }
            E::DuplicateStateId { index, .. } => {
                let id = position(*index);
                self.state_name(id).or_else(|| self.state(id))
            }
            E::EmptyStateId { index } => self.state(position(*index)),
            E::DepthLimitExceeded { state, .. }
            | E::FinalInParallel { state, .. }
            | E::CompoundNoInitial(state)
            | E::ParallelWithoutRegion(state)
            | E::OrphanHistory(state)
            | E::ChildrenNotAllowed(state)
            | E::InitialActionsWithoutTarget(state)
            | E::HistoryHasActions(state)
            | E::Unreachable(state)
            | E::Deadlock(state)
            | E::SimNoTransition { state, .. }
            | E::SimFinal { state }
            | E::SimGuardBlocked { state, .. }
            | E::SimQuorumBlocked { state, .. } => self.state(position(self.place(state, place)?)),
            E::UnexpectedElement { state, .. }
            | E::UnexpectedAttribute { state, .. }
            | E::MissingElement { state, .. } => {
                let state = state.as_deref()?;
                self.state(position(self.place(state, place)?))
            }
            E::LimitExceeded { .. } => match place.state {
                Some(state) => self.state(position(state)),
                None => self.chart(),
            },
            E::ErrorsOmitted { .. } => self.chart(),
            E::Xml(_)
            | E::Json(_)
            | E::MissingAttribute { .. }
            | E::InvalidAttribute { .. }
            | E::XState(_)
            | E::XStateMismatch { state: None, .. }
            | E::Archive(_)
            | E::OutputRefused
            | E::ForbiddenDeclaration
            | E::UnexpectedKey { .. }
            | E::MissingKey { .. }
            | E::InvalidValue { .. }
            | E::Ir(_)
            | E::SimStep(_) => None,
        }
    }

    /// The position of the state an error names: that of `place`, else the
    /// first state with the id `id`.
    fn place(&self, id: &str, place: Place) -> Option<usize> {
        place
            .state
            .or_else(|| self.state_id(id).map(|state| state.index()))
    }

    fn text(&self, (start, end): (usize, usize)) -> &str {
        self.texts.get(start..end).unwrap_or_default()
    }

    /// Whether `attribute` is the unprefixed attribute `local`.
    fn named(&self, attribute: &AttributeSpan, local: &str) -> bool {
        !attribute.ext && self.text(attribute.local) == local
    }

    /// The start tag of the element at `index`.
    fn tag(&self, index: usize) -> Option<Span> {
        self.elements.get(index).map(tag_of)
    }

    /// The elements of `state`, or of the chart outside its states.
    fn owned_by(&self, state: Option<usize>) -> impl Iterator<Item = &Element> {
        let at = state.unwrap_or(self.states.len());
        let first = self.owned_first.get(at).copied().unwrap_or(0);
        let last = self.owned_first.get(at + 1).copied().unwrap_or(first);
        self.owned
            .get(first..last)
            .unwrap_or_default()
            .iter()
            .inspect(|_| note_element())
            .filter_map(|&index| self.elements.get(index))
    }

    fn attributes_of(&self, element: &Element) -> impl Iterator<Item = &AttributeSpan> {
        let (first, count) = element.attributes;
        self.attributes
            .get(first..first + count)
            .unwrap_or_default()
            .iter()
    }

    /// The unprefixed attribute `local` of the element at `index`.
    fn attribute(&self, index: usize, local: &str) -> Option<&AttributeSpan> {
        self.attributes_of(self.elements.get(index)?)
            .find(|a| self.named(a, local))
    }

    /// The words of the unprefixed attribute `local` of `element`.
    fn words_of(&self, element: &Element, local: &str) -> std::slice::Iter<'_, Word> {
        self.attributes_of(element)
            .find(|a| self.named(a, local))
            .map_or(&[][..], |a| self.words_in(a))
            .iter()
    }

    fn words_in(&self, attribute: &AttributeSpan) -> &[Word] {
        let (first, count) = attribute.words;
        self.words.get(first..first + count).unwrap_or_default()
    }

    /// The range of an id, the white space around it left out, or of the
    /// attribute when it holds none.
    fn word_of(&self, attribute: &AttributeSpan) -> Option<Span> {
        match self.words_in(attribute) {
            [word] => Some(word.span),
            _ => Some(attribute.at_fault()),
        }
    }

    /// The attributes `local`, unprefixed, of the elements of `state` named
    /// one of `elements` that stand in `transition`. A transition's own
    /// attributes come first, as its element does.
    fn texts<'t>(
        &'t self,
        state: Option<usize>,
        transition: Option<usize>,
        elements: &'static [&'static str],
        local: &'static str,
    ) -> impl Iterator<Item = &'t AttributeSpan> {
        self.owned_by(state)
            .filter(move |e| e.transition == transition && elements.contains(&e.name))
            .flat_map(move |e| self.attributes_of(e))
            .filter(move |a| self.named(a, local))
    }

    /// The first element named `name` of `state`.
    fn child(&self, state: usize, name: &str) -> Option<Span> {
        self.owned_by(Some(state))
            .find(|e| e.name == name)
            .map(tag_of)
    }

    /// The element of the `transition`-th transition of `state`, a history
    /// state's among them.
    fn transition_element(&self, state: usize, transition: usize) -> Option<&Element> {
        self.owned_by(Some(state))
            .find(|e| e.name == "transition" && e.transition == Some(transition))
    }

    /// The start tag of a transition of `state`, or the state's own when no
    /// transition is named.
    fn transition_or_state(&self, state: usize, transition: Option<usize>) -> Option<Span> {
        match transition {
            Some(index) => self.transition_element(state, index).map(tag_of),
            None => self.state(position(state)),
        }
    }

    /// The attribute `local` of a transition, or its start tag when it
    /// writes none.
    fn transition_part(&self, state: usize, transition: usize, local: &str) -> Option<Span> {
        let element = self.transition_element(state, transition)?;
        Some(self.part_of(element, local))
    }

    /// The attribute `local` of `element`, or its start tag when it writes
    /// none.
    fn part_of(&self, element: &Element, local: &str) -> Span {
        self.attributes_of(element)
            .find(|a| self.text(a.local) == local)
            .map_or_else(|| tag_of(element), AttributeSpan::at_fault)
    }

    /// The `repeat`-th word `id` of a transition's targets.
    fn target(&self, state: usize, transition: usize, id: &str, repeat: usize) -> Option<Span> {
        let element = self.transition_element(state, transition)?;
        let word = self
            .words_of(element, "target")
            .filter(|word| self.text(word.text) == id)
            .nth(repeat);
        Some(word.map_or_else(|| tag_of(element), |word| word.span))
    }

    /// The `repeat`-th word `id` of the initial list of a state, written as
    /// an attribute or as the transition of an `<initial>`, or of the chart.
    fn initial(&self, state: Option<usize>, id: &str, repeat: usize) -> Option<Span> {
        self.owned_by(state)
            .filter(|e| e.transition.is_none())
            .flat_map(|e| {
                let list = if e.name == "transition" {
                    "target"
                } else {
                    "initial"
                };
                self.words_of(e, list)
            })
            .filter(|word| self.text(word.text) == id)
            .nth(repeat)
            .map(|word| word.span)
            .or_else(|| match state {
                Some(state) => self.state(position(state)),
                None => self.chart(),
            })
    }

    /// The range of a data, send or invoke id written before in the
    /// document: the `repeat`-th such id at the place the error names, the
    /// first in the document left out.
    fn repeated_id(
        &self,
        kind: IdKind,
        state: Option<&str>,
        transition: Option<usize>,
        id: &str,
        place: Place,
    ) -> Option<Span> {
        let element = match kind {
            IdKind::Data => "data",
            IdKind::Send => "send",
            IdKind::Invoke => "invoke",
        };
        let state = match state {
            Some(state) => Some(self.place(state, place)?),
            None => None,
        };
        // A send of a state's content comes before those of its transitions
        // in the order of validation, and may be written after them, so the
        // occurrence validation reads first need not be the first written.
        let here = |e: &Element| e.state == state && e.transition == transition;
        let written = || {
            self.elements
                .iter()
                .filter(|e| e.name == element)
                .filter_map(|e| Some((e, self.id_of(e, id)?)))
        };
        let elsewhere = written().any(|(e, _)| !here(e));
        let first = usize::from(!elsewhere);
        let mut at = written().filter(|(e, _)| here(e)).map(|(_, a)| a);
        at.nth(place.repeat + first)
            .and_then(|a| self.word_of(a))
            .or_else(|| self.transition_or_state(state?, transition))
            .or_else(|| self.chart())
    }

    /// The `id` attribute of `element` when it holds `id`.
    fn id_of(&self, element: &Element, id: &str) -> Option<&AttributeSpan> {
        self.attributes_of(element)
            .find(|a| self.named(a, "id") && self.text(a.value).trim_matches(is_xml_space) == id)
    }

    /// The range of `text`, held by `field` at the place the error names.
    fn field(
        &self,
        field: Field,
        state: Option<&str>,
        transition: Option<usize>,
        text: &str,
        place: Place,
    ) -> Option<Span> {
        let state = match state {
            Some(state) => Some(self.place(state, place)?),
            None => None,
        };
        let around = || match state {
            Some(state) => self.transition_or_state(state, transition),
            None => self.chart(),
        };
        let (elements, local) = match (field, holder(field)) {
            (Field::StateInitial, _) => return self.initial(state, text, place.repeat),
            (_, Ok(found)) => found,
            (Field::ExtensionName | Field::ExtensionValue, _) => {
                return self
                    .owned_by(state)
                    .filter(|e| e.transition == transition)
                    .flat_map(|e| self.attributes_of(e))
                    .filter(|a| a.ext && [a.local, a.value].iter().any(|t| self.text(*t) == text))
                    .nth(place.repeat)
                    .map(AttributeSpan::whole)
                    .or_else(around);
            }
            (_, Err(elements)) => {
                return self
                    .owned_by(state)
                    .find(|e| e.transition == transition && elements.contains(&e.name))
                    .map(tag_of)
                    .or_else(around);
            }
        };
        self.texts(state, transition, elements, local)
            .filter_map(|a| {
                if self.text(a.value).trim_matches(is_xml_space) == text {
                    return self.word_of(a);
                }
                let word = self
                    .words_in(a)
                    .iter()
                    .find(|word| self.text(word.text) == text)?;
                Some(word.span)
            })
            .nth(place.repeat)
            .or_else(around)
    }
}

/// Where the warnings about one state point.
pub(crate) struct WarningPlaces<'t> {
    table: &'t SpanTable,
    state: usize,
    /// The element of each transition.
    transitions: Vec<&'t Element>,
    /// The elements that raise an internal event inside an `<if>` or a
    /// `<foreach>`, by the transition they stand in, in document order.
    nested: HashMap<Option<usize>, VecDeque<Span>>,
}

impl WarningPlaces<'_> {
    /// The range of `warning`, one about the state. Of warnings equal to one
    /// another, each call gives the next one's.
    pub(crate) fn next(&mut self, warning: &Warning) -> Option<Span> {
        match warning {
            Warning::SeveralEventDescriptors { transition, .. }
            | Warning::EventPrefixOverlap { transition, .. } => {
                let element = self.transitions.get(*transition)?;
                Some(self.table.part_of(element, "event"))
            }
            Warning::NestedRaise { transition, .. } => self.nested.get_mut(transition)?.pop_front(),
            Warning::HistoryWithoutDefault(_) => self.table.state(position(self.state)),
            Warning::SkippedElement { .. }
            | Warning::SkippedAttribute { .. }
            | Warning::DroppedKey { .. }
            | Warning::RedundantTarget { .. } => None,
        }
    }
}

/// The start tag of `element`.
fn tag_of(element: &Element) -> Span {
    Span::between(element.start, element.tag_end)
}

/// What the reader records of one state, each by the element's number.
#[derive(Default)]
pub(crate) struct StateSpans {
    /// Its transitions, in document order.
    pub(crate) transitions: Vec<usize>,
    /// Whether it is a history state, whose transition is no row.
    pub(crate) history: bool,
    /// Its actions in the order of [`SpanTable::action`].
    pub(crate) actions: Vec<usize>,
}

/// An attribute as the reader hands it to the table: the byte ranges of its
/// name and its value in the source, and what the reader read, whether it is
/// in the extension namespace, its local name and its value; `None` for an
/// attribute it skipped with a warning.
pub(crate) struct ReadAttribute<'e> {
    pub(crate) read: Option<(bool, &'e str, &'e str)>,
    pub(crate) name: Range<usize>,
    pub(crate) written: Range<usize>,
}

/// The table as the reader builds it, with a cursor that carries the line
/// and the column forward with the offset. The reader records each part when
/// it reads it, in the order of the source, so the table costs one pass over
/// the source.
pub(crate) struct SpanBuilder {
    table: SpanTable,
    per_state: Vec<StateSpans>,
    /// The states that are open.
    open_states: Vec<usize>,
    /// The transition the reader is in, of the innermost open state.
    transition: Option<usize>,
    cursor: Position,
}

/// The state id of the pre-order position `index`.
fn position(index: usize) -> StateId {
    StateId::new(u32::try_from(index).unwrap_or(u32::MAX))
}

/// Whether the reader reads the attribute `local` of an element as one name
/// or a list of names, whose words the table keeps.
fn holds_words(element: &str, local: &str) -> bool {
    matches!(
        (element, local),
        ("transition", "target" | "event")
            | ("scxml" | "state" | "parallel" | "final", "initial")
            | ("cancel", "sendid")
            | (_, "id")
    )
}

impl SpanBuilder {
    /// An empty table, its cursor at the start of the source.
    pub(crate) fn new() -> Self {
        Self {
            table: SpanTable::default(),
            per_state: Vec::new(),
            open_states: Vec::new(),
            transition: None,
            cursor: Position::START,
        }
    }

    /// The position of byte `offset` of `src`, which is not before the last
    /// one asked for.
    fn at(&mut self, src: &[u8], offset: usize) -> Position {
        let end = offset.min(src.len());
        let start = self.cursor.offset.min(end);
        self.cursor = self.cursor.after(src.get(start..end).unwrap_or_default());
        self.cursor
    }

    /// Keep `text` in the table: its bounds in `texts`.
    fn text(&mut self, text: &str) -> (usize, usize) {
        let start = self.table.texts.len();
        self.table.texts.push_str(text);
        (start, self.table.texts.len())
    }

    /// Record a start tag: the element's name in the vocabulary, the range
    /// of the tag and its attributes in document order. Returns the
    /// element's number.
    pub(crate) fn element<'e>(
        &mut self,
        src: &str,
        name: &'static str,
        tag: Range<usize>,
        attributes: impl Iterator<Item = ReadAttribute<'e>>,
    ) -> usize {
        let bytes = src.as_bytes();
        let start = self.at(bytes, tag.start);
        let first = self.table.attributes.len();
        for read in attributes {
            let from = self.at(bytes, read.name.start);
            let named = Span::between(from, self.at(bytes, read.name.end));
            let value = self.at(bytes, read.written.start);
            let Some((ext, local, text)) = read.read else {
                let quote = self.at(bytes, read.written.end + 1);
                self.table.warnings.push(Span::between(from, quote));
                continue;
            };
            let word = self.table.words.len();
            let local_at = self.text(local);
            let value_at = self.text(text);
            if !ext && holds_words(name, local) {
                let raw = src.get(read.written.clone()).unwrap_or_default();
                let value_text = text;
                let texts = xml_tokens(text);
                for (range, text) in raw_words(raw).zip(texts) {
                    let from = self.at(bytes, read.written.start + range.start);
                    let to = self.at(bytes, read.written.start + range.end);
                    let start = value_at.0 + offset_in(value_text, text);
                    self.table.words.push(Word {
                        text: (start, start + text.len()),
                        span: Span::between(from, to),
                    });
                }
            }
            let written = Span::between(value, self.at(bytes, read.written.end));
            self.table.attributes.push(AttributeSpan {
                ext,
                local: local_at,
                value: value_at,
                name: named,
                written,
                words: (word, self.table.words.len() - word),
            });
        }
        let end = self.at(bytes, tag.end);
        self.table.elements.push(Element {
            name,
            start,
            tag_end: end,
            end,
            state: self.open_states.last().copied(),
            transition: self.transition,
            attributes: (first, self.table.attributes.len() - first),
        });
        self.table.elements.len() - 1
    }

    /// Record that the element `index` ends at byte `offset`.
    pub(crate) fn close(&mut self, index: usize, src: &[u8], offset: usize) {
        let end = self.at(src, offset);
        if let Some(element) = self.table.elements.get_mut(index) {
            element.end = end;
        }
    }

    /// Record that the element `index` ends where the element `next` starts.
    pub(crate) fn close_before(&mut self, index: usize, next: usize) {
        let end = self.table.elements.get(next).map(|next| next.start);
        if let (Some(element), Some(end)) = (self.table.elements.get_mut(index), end) {
            element.end = end;
        }
    }

    /// Record that the element `index` stands in the innermost open state
    /// and in the transition the reader is in.
    pub(crate) fn adopt(&mut self, index: usize) {
        if let Some(element) = self.table.elements.get_mut(index) {
            element.state = self.open_states.last().copied();
            element.transition = self.transition;
        }
    }

    /// Record that the reader skips the element `index` with a warning, which
    /// is the warning after the first `kept`: those of its attributes go.
    pub(crate) fn skipped(&mut self, index: usize, kept: usize) {
        self.table.warnings.truncate(kept);
        self.table.warnings.extend(self.table.tag(index));
    }

    /// Record the element `index` as the document element.
    pub(crate) fn chart(&mut self, index: usize) {
        self.table.chart = Some(index);
    }

    /// Record the next state in pre-order: its id and its element. Returns
    /// its position. The empty id, of a state written without one, is not
    /// recorded: [`Self::name`] records the id the reader generates for it.
    pub(crate) fn state(&mut self, id: &str, element: usize) -> usize {
        let index = self.table.states.len();
        self.table.states.push(element);
        if !id.is_empty() {
            self.name(index, id);
        }
        self.per_state.push(StateSpans::default());
        self.open_states.push(index);
        self.transition = None;
        if let Some(element) = self.table.elements.get_mut(element) {
            element.state = Some(index);
            element.transition = None;
        }
        index
    }

    /// Record that the element `element` is the `index`-th transition of the
    /// innermost open state, which the reader is in unless it is `empty`.
    pub(crate) fn transition(&mut self, element: usize, index: usize, empty: bool) {
        self.transition = (!empty).then_some(index);
        if let Some(element) = self.table.elements.get_mut(element) {
            element.transition = Some(index);
        }
    }

    /// Record that the reader left the transition it was in.
    pub(crate) fn leave_transition(&mut self) {
        self.transition = None;
    }

    /// Record `id` as the id of the state at the pre-order position `index`,
    /// unless a state before it holds that id.
    pub(crate) fn name(&mut self, index: usize, id: &str) {
        self.table
            .ids
            .entry(CompactString::from(id))
            .or_insert_with(|| position(index));
    }

    /// Record what the reader collected for the state at `index`, which
    /// ends.
    pub(crate) fn finish_state(&mut self, index: usize, spans: StateSpans) {
        self.open_states.pop();
        if let Some(slot) = self.per_state.get_mut(index) {
            *slot = spans;
        }
    }

    /// The table, with the rows numbered.
    pub(crate) fn finish(self) -> SpanTable {
        let mut table = self.table;
        // The rows in document order, which is the order of the offsets of
        // their elements, as `resolve` numbers them; within a state, that is
        // the order written.
        let mut written: Vec<(usize, usize)> = Vec::new();
        for (index, state) in self.per_state.into_iter().enumerate() {
            if state.history {
                table.rows.push((written.len(), 0));
                if let Some(first) = state.transitions.first() {
                    table.history_defaults.insert(index, *first);
                }
            } else {
                table.rows.push((written.len(), state.transitions.len()));
                written.extend(state.transitions.iter().map(|element| (*element, index)));
            }
            table.actions.push(state.actions);
        }
        // Each state's next slot in `row_ids`, from its first.
        let mut next: Vec<usize> = table.rows.iter().map(|&(first, _)| first).collect();
        table.row_ids = vec![TransitionId::new(0); written.len()];
        // The elements are numbered in document order.
        written.sort_by_key(|&(element, _)| element);
        for (row, (element, index)) in written.into_iter().enumerate() {
            if let Some(at) = next.get_mut(index) {
                if let Some(slot) = table.row_ids.get_mut(*at) {
                    *slot = TransitionId::new(u32::try_from(row).unwrap_or(u32::MAX));
                }
                *at += 1;
            }
            table.transitions.push(element);
        }
        table.group_elements();
        table.nest_states();
        table
    }
}

impl SpanTable {
    /// Finds each state's parent: the last state before it that ends after
    /// it starts.
    fn nest_states(&mut self) {
        let mut open: Vec<(usize, usize)> = Vec::new();
        for (index, element) in self.states.iter().enumerate() {
            let Some(element) = self.elements.get(*element) else {
                return;
            };
            while open
                .last()
                .is_some_and(|&(_, end)| end <= element.start.offset)
            {
                open.pop();
            }
            self.parents.push(open.last().map(|&(parent, _)| parent));
            open.push((index, element.end.offset));
        }
    }

    /// Lists the elements by the state they belong to, the chart's last,
    /// each group in document order: a counting sort.
    fn group_elements(&mut self) {
        let states = self.states.len();
        let mut next = vec![0usize; states + 2];
        let slot = |element: &Element| element.state.unwrap_or(states);
        for element in &self.elements {
            if let Some(count) = next.get_mut(slot(element) + 1) {
                *count += 1;
            }
        }
        let mut sum = 0;
        for count in &mut next {
            sum += *count;
            *count = sum;
        }
        self.owned_first.clone_from(&next);
        self.owned = vec![0; self.elements.len()];
        for (index, element) in self.elements.iter().enumerate() {
            if let Some(at) = next.get_mut(slot(element)) {
                if let Some(place) = self.owned.get_mut(*at) {
                    *place = index;
                }
                *at += 1;
            }
        }
    }
}

/// The byte ranges of the words of a raw attribute value: the parts between
/// XML white space, written as itself or as a character reference, which
/// are the words of the value once its references are replaced. The value is
/// kept as written when one of them names nothing, and so are its words. A
/// reference is looked for up to the next `&`, so the work is linear in the
/// value.
pub(crate) fn raw_words(raw: &str) -> impl Iterator<Item = Range<usize>> {
    let replaced = resolves(raw);
    let mut at = 0;
    std::iter::from_fn(move || {
        let mut start = None;
        while let Some(rest) = raw.get(at..) {
            let Some(c) = rest.chars().next() else { break };
            note_word_bytes(c.len_utf8());
            let reference = replaced.then(|| reference(rest)).flatten();
            let (length, space) = match reference {
                Some(name) => {
                    let named = resolve_reference(name);
                    let space = matches!(named, Ok(Replacement::Char(c)) if is_xml_space(c));
                    (name.len() + 2, space)
                }
                None => (c.len_utf8(), is_xml_space(c)),
            };
            if space && let Some(start) = start {
                return Some(start..at);
            }
            if !space && start.is_none() {
                start = Some(at);
            }
            at += length;
        }
        start.map(|start| start..raw.len())
    })
}

/// The name of the reference at the start of `text`.
fn reference(text: &str) -> Option<&str> {
    let rest = text.strip_prefix('&')?;
    let end = rest.find([';', '&']);
    note_word_bytes(end.unwrap_or(rest.len()));
    let (name, after) = rest.split_at_checked(end?)?;
    after.starts_with(';').then_some(name)
}

/// Whether each `&` of `raw` starts a reference the reader replaces.
fn resolves(raw: &str) -> bool {
    raw.match_indices('&').all(|(at, _)| {
        let name = raw.get(at..).and_then(reference);
        name.is_some_and(|name| resolve_reference(name).is_ok())
    })
}

/// The byte offset of `part`, a slice of `src`, in it.
pub(crate) fn offset_in(src: &str, part: &str) -> usize {
    (part.as_ptr() as usize).saturating_sub(src.as_ptr() as usize)
}

/// Counts the work of the table in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_cursor_byte() {}

#[cfg(not(test))]
#[inline(always)]
fn note_word_bytes(_: usize) {}

#[cfg(not(test))]
#[inline(always)]
fn note_element() {}

// Thread-local, since the unit tests of one binary run in parallel.
#[cfg(test)]
thread_local! {
    /// Bytes the cursor passed on this thread.
    pub(crate) static CURSOR_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Bytes [`raw_words`] read on this thread, one read again among them.
    pub(crate) static WORD_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Elements of a state read on this thread, one read again among them.
    pub(crate) static ELEMENTS_READ: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_cursor_byte() {
    CURSOR_BYTES.with(|count| count.set(count.get() + 1));
}

#[cfg(test)]
fn note_word_bytes(bytes: usize) {
    WORD_BYTES.with(|count| count.set(count.get() + bytes as u64));
}

#[cfg(test)]
fn note_element() {
    ELEMENTS_READ.with(|count| count.set(count.get() + 1));
}
