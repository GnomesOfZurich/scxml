//! The allocations, the work and the facts of each case of the
//! `step_scale` benchmarks, one table row per case and engine:
//!
//! `case engine size blocks work active actions outcome`
//!
//! `blocks` counts the blocks one run asks the allocator for, after one
//! warm run. `work` is the generated module's work, counted by its hooks
//! (the rows selection reads, the conflict tests of conflict removal, the
//! states the domain walks visit and the ancestors they step over, the
//! states the exit sets, history records and final-state tests read, and
//! the verdicts and the earlier rows `available` reads), which a driver of
//! its own fills in; it is `-`
//! for the interpreter, whose work counters are compiled into its unit
//! tests only. `active` is the number of active states after the run and a
//! 64-bit FNV-1a hash of their ids; `actions` and `outcome` are the run's.
//!
//! The facts are checked as `step_scale` checks them. Run without
//! `--bench`, or with `--test`, every case runs at its small sizes. Nothing
//! here asserts a count: the table is a record to compare.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;

use scxml::interpret::{Env, guards_by_text};

#[path = "scale/cases.rs"]
pub mod cases;
#[path = "scale/charts.rs"]
pub mod charts;
#[path = "scale/driver.rs"]
pub mod driver;
#[path = "scale/mode.rs"]
pub mod mode;

use cases::{Interpreted, Plan};
use driver::Variant;
use mode::Mode;

/// The system allocator, counting the blocks the current thread asks for,
/// so that the compiles that run on other threads do not count.
struct Counting;

thread_local! {
    static BLOCKS: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is a thread-local cell, initialised without allocating.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        BLOCKS.with(|b| b.set(b.get() + 1));
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        BLOCKS.with(|b| b.set(b.get() + 1));
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn main() {
    let mode = Mode::current();
    if mode == Mode::List {
        return;
    }
    let specs = cases::specs(mode);
    mode::check_sizes(&specs);
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let plan = Plan::build(specs, &env);
    let mut drivers = driver::start_all("step_allocations", &plan, Variant::Counting, mode);
    println!("check the_counting_driver_filled_three_hooks ok");
    mode::check_facts(&plan, &mut drivers, &env);

    println!("case\tengine\tsize\tblocks\twork\tactive\tactions\toutcome");
    for case in &plan.cases {
        let spec = &case.spec;
        let name = format!("{}/{}", spec.group, spec.name);
        if spec.engines.interpreter() {
            let interpreted = Interpreted::new(case, &plan.charts);
            drop(black_box(interpreted.run(0, &env)));
            let before = BLOCKS.with(Cell::get);
            let out = black_box(interpreted.run(0, &env));
            let blocks = BLOCKS.with(Cell::get) - before;
            drop(out);
            let facts = interpreted.facts(&env);
            println!(
                "{name}\tinterpreter\t{}\t{blocks}\t-\t{}\t{}\t{}",
                spec.size,
                facts.active_digest(),
                facts.actions,
                facts.outcome
            );
        }
        if spec.engines.generated() {
            let label = &plan.charts[case.chart].label;
            let key = spec.key();
            let driver = drivers
                .get_mut(label)
                .unwrap_or_else(|| panic!("{key}: no driver of {label}"));
            let (blocks, work) = driver.count(&key);
            let facts = driver.facts(&key);
            println!(
                "{name}\tgenerated\t{}\t{blocks}\t{work}\t{}\t{}\t{}",
                spec.size,
                facts.active_digest(),
                facts.actions,
                facts.outcome
            );
        }
    }
}
