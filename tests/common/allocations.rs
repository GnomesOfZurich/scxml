//! The allocation tests' common parts: a counting allocator, a sink that
//! keeps no text, the charts the tests measure and the bounds they hold.
//!
//! The module declares the binary's global allocator: the system allocator,
//! counting every block asked for and every block grown. A binary that
//! declares it holds one test, which measures every chart in turn, so no
//! other test allocates while a chart is measured.

use std::alloc::{GlobalAlloc, Layout, System};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use scxml::model::{State, Statechart, Transition};

/// The system allocator, counting every block asked for and every block
/// grown.
struct Counting;

static ASKED: AtomicU64 = AtomicU64::new(0);

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is an atomic add.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ASKED.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ASKED.fetch_add(1, Ordering::Relaxed);
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The allocations `f` makes while it runs, and what it returns.
pub fn counted<T>(f: impl FnOnce() -> T) -> (u64, T) {
    let before = ASKED.load(Ordering::Relaxed);
    let value = f();
    (ASKED.load(Ordering::Relaxed) - before, value)
}

/// A sink that counts the bytes written and keeps none of them.
#[derive(Default)]
pub struct Discard {
    pub bytes: usize,
}

impl fmt::Write for Discard {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.bytes += s.len();
        Ok(())
    }
}

/// `n` states in a row, `s0` to `s{n-1}`, each with a transition to the
/// next and the last one final: the chain of the export benchmarks.
pub fn flat(n: usize) -> Statechart {
    let mut states = Vec::with_capacity(n);
    for i in 0..n - 1 {
        let mut s = State::atomic(format!("s{i}"));
        s.transitions
            .push(Transition::new("next", format!("s{}", i + 1)));
        states.push(s);
    }
    states.push(State::final_state(format!("s{}", n - 1)));
    Statechart::new("s0", states)
}

/// `groups` compound states in a row, each holding `size` states in a row
/// and moving on to the next compound state from its last one.
pub fn compound(groups: usize, size: usize) -> Statechart {
    let mut states = Vec::with_capacity(groups);
    for g in 0..groups {
        let mut children = Vec::with_capacity(size);
        for i in 0..size {
            let mut s = State::atomic(format!("g{g}_s{i}"));
            let target = if i + 1 < size {
                format!("g{g}_s{}", i + 1)
            } else {
                format!("g{}", (g + 1) % groups)
            };
            s.transitions.push(Transition::new("next", target));
            children.push(s);
        }
        states.push(State::compound(
            format!("g{g}"),
            format!("g{g}_s0"),
            children,
        ));
    }
    Statechart::new("g0", states)
}

/// One parallel state of `regions` regions, each `depth` states in a row
/// ending in a final state: the parallel chart the benchmarks of the other
/// passes generate.
pub fn parallel(regions: usize, depth: usize) -> Statechart {
    let mut region_states = Vec::with_capacity(regions);
    for r in 0..regions {
        let mut children = Vec::with_capacity(depth);
        for d in 0..depth - 1 {
            let mut s = State::atomic(format!("r{r}_s{d}"));
            s.transitions
                .push(Transition::new("next", format!("r{r}_s{}", d + 1)));
            children.push(s);
        }
        children.push(State::final_state(format!("r{r}_s{}", depth - 1)));
        region_states.push(State::compound(
            format!("region{r}"),
            format!("r{r}_s0"),
            children,
        ));
    }
    Statechart::new("par", vec![State::parallel("par", region_states)])
}

/// A shape of chart at 500 states and at 5,000: its name, the two charts
/// and the names of their sizes.
pub type Shape = (&'static str, [Statechart; 2], [&'static str; 2]);

/// The flat, the compound and the parallel chart, each at 500 states and at
/// 5,000.
pub fn shapes() -> [Shape; 3] {
    [
        ("flat", [flat(500), flat(5_000)], ["500", "5000"]),
        (
            "compound",
            [compound(50, 10), compound(500, 10)],
            ["50 x 10", "500 x 10"],
        ),
        (
            "parallel",
            [parallel(10, 50), parallel(100, 50)],
            ["10 x 50", "100 x 50"],
        ),
    ]
}

/// The counts of one shape: its name, the names of its two sizes and the
/// allocations of each.
pub type Counts = (&'static str, [&'static str; 2], [u64; 2]);

/// Print what `what` allocates for each shape and size, and return a line
/// for each count over `ceiling` and for each shape whose count grows more
/// than `growth` times from 500 states to 5,000.
pub fn over_bounds(what: &str, counts: &[Counts], ceiling: u64, growth: u64) -> Vec<String> {
    let mut over = Vec::new();
    for &(shape, sizes, [small, large]) in counts {
        for (size, count) in sizes.iter().zip([small, large]) {
            println!("{shape} {size}: {what} {count} allocations");
            if count > ceiling {
                over.push(format!(
                    "{shape} {size}: {what} {count} allocations, over {ceiling}"
                ));
            }
        }
        if large > growth * small {
            over.push(format!(
                "{shape}: {what} allocations grew from {small} at {} to {large} at {}, \
                 over {growth} times",
                sizes[0], sizes[1]
            ));
        }
    }
    over
}
