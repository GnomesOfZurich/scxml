//! The bounded depth type of the crate's depth limits.

/// A depth limit for state trees: at most `Depth::CEILING`.
///
/// A top-level state is at depth 0, and a limit is the greatest depth that
/// is kept (see [`crate::DEFAULT_MAX_DEPTH`]). No limit above the ceiling can
/// be built, so no function has to refuse one.
///
/// The ceiling is measured in the debug profile on a thread with a 2 MiB
/// stack (the default of a spawned thread), with a chart whose deepest state
/// holds actions nested [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) levels
/// through `<elseif>` branches, as does its state at
/// [`crate::DEFAULT_MAX_DEPTH`]. These return on it:
///
/// - with states nested four times the ceiling deep, the derived `Clone`,
///   `PartialEq`, `Hash`, `Debug` and `Serialize` impls of
///   [`Statechart`](crate::Statechart), [`crate::diff::diff`] and
///   [`crate::stats()`] (which recurse neither per level of states nor per
///   level of actions), and with the `rkyv` feature the archive: the chart
///   is serialised, its bytes pass the validator of `from_archived_bytes`
///   bounded for that depth, and it is deserialised;
/// - with states nested as deep as the ceiling, [`crate::resolve_with`] with
///   a [`max_depth`](crate::ResolveLimits::max_depth) of the ceiling, the
///   deepest its limit lets it go, whose default entry recurses once per
///   level of states: it is measured on a quarter of that stack, which keeps
///   the same margin.
///
/// The derived impls bound the margin: they return at eight times the
/// ceiling, 1,024 levels of states, and overflow that stack at sixteen
/// times, while `diff` and `stats` reach the deepest state of a chart
/// nested 64 times the ceiling deep, 8,192 levels.
///
/// The derived `Deserialize` of [`Statechart`](crate::Statechart) is not
/// measured against the ceiling: it recurses once per level of states and of
/// actions and is bounded only by the reader that drives it.
/// `serde_json::from_str`, for a caller who uses it directly, refuses the
/// 128th level of JSON nesting, about 63 levels of states; a reader without
/// such a limit recurses as deep as its input nests. The crate's chart JSON
/// reader, `parse_json`, reads each state and each action through it from a
/// text of its own and keeps no call depth per level, and the XML reader
/// keeps a stack of its own for nested states and actions. Both are
/// measured with states nested four times the ceiling deep: on the 2 MiB
/// stack they return for a text whose deepest state holds actions nested
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) levels below a top-level
/// action, and they return at 64 times the ceiling as well. Both read no
/// state deeper than their depth limit: [`crate::DEFAULT_MAX_DEPTH`] for
/// `parse_xml` and `parse_json`, and the caller's, up to the ceiling, for
/// the untrusted entries. The XState readers read no deeper either, and are
/// measured with states nested four times the ceiling deep. On the 2 MiB
/// stack their reader of a text, which keeps a stack of its own, returns
/// for a text whose deepest state holds actions nested
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) levels below a top-level
/// action, and so do the conversion of what it read, the check of a
/// `serde_json::Value`'s nesting and the conversion of the value. The text
/// and the value return at 64 times the ceiling as well, the largest factor
/// measured.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Depth(usize);

impl Depth {
    /// The greatest depth any limit of the crate may hold: 128.
    ///
    /// It is the largest power of two at which the measurement in the
    /// documentation of [`Depth`] passes at four times the value, 512 levels
    /// of states, in the debug profile on a 2 MiB thread stack: the derived
    /// impls but `Deserialize`, with `diff` and `stats` reaching the deepest
    /// state, and the archive; and `resolve_with` at the value on a 512 KiB
    /// stack.
    pub const CEILING: usize = 128;

    /// [`crate::DEFAULT_MAX_DEPTH`] as a `Depth`.
    pub const DEFAULT: Depth = Depth(crate::DEFAULT_MAX_DEPTH);

    /// The limit `depth`, or `None` when `depth` is greater than [`CEILING`](Self::CEILING).
    pub const fn new(depth: usize) -> Option<Depth> {
        if depth > Self::CEILING {
            None
        } else {
            Some(Depth(depth))
        }
    }

    /// The limit as a number.
    pub const fn get(self) -> usize {
        self.0
    }
}

// The default limit lies within the ceiling.
const _: () = assert!(crate::DEFAULT_MAX_DEPTH <= Depth::CEILING);

impl Default for Depth {
    /// [`Depth::DEFAULT`].
    fn default() -> Self {
        Depth::DEFAULT
    }
}

impl From<Depth> for usize {
    fn from(depth: Depth) -> usize {
        depth.get()
    }
}

#[cfg(test)]
mod tests {
    use super::Depth;

    #[test]
    fn depth_new_refuses_above_the_ceiling() {
        assert_eq!(
            Depth::new(Depth::CEILING).map(Depth::get),
            Some(Depth::CEILING)
        );
        assert_eq!(Depth::new(Depth::CEILING + 1), None);
        assert_eq!(Depth::new(0).map(Depth::get), Some(0));
        assert_eq!(Depth::new(7).map(usize::from), Some(7));
        assert_eq!(Depth::default().get(), crate::DEFAULT_MAX_DEPTH);
        assert_eq!(Depth::DEFAULT, Depth::default());
    }
}
