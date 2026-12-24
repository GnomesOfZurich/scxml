//! The bounds of a resolved chart.

use crate::depth::Depth;

/// Bounds on the size of a resolved chart, applied by
/// [`resolve_with`](super::resolve_with) and, with the `json` feature, by
/// `ResolvedChart::from_json_with`; [`resolve`](super::resolve()) applies
/// the default. Build with `ResolveLimits::default()` and the setters.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ResolveLimits {
    max_depth: Depth,
    max_states: usize,
    max_rows: usize,
    max_entry_ids: usize,
    max_json_bytes: usize,
    max_history_steps: usize,
}

impl ResolveLimits {
    /// The greatest depth of a state, counted from 0 at the top level
    /// (default: [`Depth::DEFAULT`]). `resolve_with` refuses a deeper state
    /// as [`DepthLimitExceeded`](crate::ScxmlError::DepthLimitExceeded), and
    /// `ResolvedChart::from_json_with` refuses one in the chart it reads as
    /// [`IrError::TooDeep`](super::IrError::TooDeep), through `check_with`.
    pub const fn max_depth(&self) -> Depth {
        self.max_depth
    }

    /// The same limits with another [`max_depth`](Self::max_depth).
    pub const fn with_max_depth(mut self, value: Depth) -> Self {
        self.max_depth = value;
        self
    }

    /// The most states of a chart (default: 100,000). `resolve_with`
    /// refuses more, counted before any table is built, and
    /// `ResolvedChart::from_json_with` refuses more in the chart it reads, as
    /// [`LimitExceeded`](crate::ScxmlError::LimitExceeded) with
    /// [`Limit::States`](crate::Limit::States).
    pub const fn max_states(&self) -> usize {
        self.max_states
    }

    /// The same limits with another [`max_states`](Self::max_states).
    pub const fn with_max_states(mut self, value: usize) -> Self {
        self.max_states = value;
        self
    }

    /// The most transitions of a chart (default: 1,000,000). `resolve_with`
    /// refuses more, counted before any table is built, and
    /// `ResolvedChart::from_json_with` refuses more in the table it reads, as
    /// [`LimitExceeded`](crate::ScxmlError::LimitExceeded) with
    /// [`Limit::Transitions`](crate::Limit::Transitions).
    pub const fn max_rows(&self) -> usize {
        self.max_rows
    }

    /// The same limits with another [`max_rows`](Self::max_rows).
    pub const fn with_max_rows(mut self, value: usize) -> Self {
        self.max_rows = value;
        self
    }

    /// The most state ids the entry sets of a resolved chart list together
    /// (default: 10,000,000). `resolve_with` stops building the entry sets
    /// at the first id past the bound and refuses the chart as
    /// [`LimitExceeded`](crate::ScxmlError::LimitExceeded) with
    /// [`Limit::EntryIds`](crate::Limit::EntryIds), whose `actual` is the
    /// bound plus one.
    pub const fn max_entry_ids(&self) -> usize {
        self.max_entry_ids
    }

    /// The same limits with another [`max_entry_ids`](Self::max_entry_ids).
    pub const fn with_max_entry_ids(mut self, value: usize) -> Self {
        self.max_entry_ids = value;
        self
    }

    /// The most bytes of a resolved chart's JSON text (default: 64 MiB).
    /// `ResolvedChart::from_json_with` refuses a longer text before it reads
    /// it, as [`LimitExceeded`](crate::ScxmlError::LimitExceeded) with
    /// [`Limit::InputBytes`](crate::Limit::InputBytes).
    pub const fn max_json_bytes(&self) -> usize {
        self.max_json_bytes
    }

    /// The same limits with another [`max_json_bytes`](Self::max_json_bytes).
    pub const fn with_max_json_bytes(mut self, value: usize) -> Self {
        self.max_json_bytes = value;
        self
    }

    /// The most steps through the defaults of history states that the check
    /// of a resolved chart's JSON may take (default: 1,000,000), as
    /// `InputLimits::max_history_steps` counts them. Only
    /// `ResolvedChart::from_json_with` applies it, and refuses more as
    /// [`LimitExceeded`](crate::ScxmlError::LimitExceeded) with
    /// [`Limit::HistorySteps`](crate::Limit::HistorySteps); `resolve_with`
    /// and `check_with` do not.
    pub const fn max_history_steps(&self) -> usize {
        self.max_history_steps
    }

    /// The same limits with another [`max_history_steps`](Self::max_history_steps).
    pub const fn with_max_history_steps(mut self, value: usize) -> Self {
        self.max_history_steps = value;
        self
    }
}

impl Default for ResolveLimits {
    fn default() -> Self {
        Self {
            max_depth: Depth::DEFAULT,
            max_states: 100_000,
            max_rows: 1_000_000,
            max_entry_ids: 10_000_000,
            max_json_bytes: 67_108_864,
            max_history_steps: 1_000_000,
        }
    }
}
