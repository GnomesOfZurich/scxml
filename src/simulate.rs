//! Lightweight simulation executor for testing statechart behavior.
//!
//! **Not a production runtime.** A way to verify that a statechart reaches
//! expected states given a sequence of events. The simulator is a client of
//! the reference interpreter (`interpret::Machine`) and exists only with the
//! `interpret` feature, so it runs the interpreter's semantics: hierarchy,
//! parallel regions, history, eventless transitions and internal events.
//! Use compiled native types for production.
//!
//! The caller's guard evaluator decides guards and quorums: a transition's
//! `gnomes:quorum` blocks it until the evaluator's `quorum_met` answers that
//! the quorum is met, and `send` reports a quorum that is not met as
//! `SimQuorumBlocked`. The simulator keeps no clock. A delayed transition
//! with an event fires as soon as its event is sent; an eventless delayed
//! transition waits for its timer. `Simulator::pending_timers` lists the
//! delayed transitions of the active states, and `Simulator::fire` takes one
//! by its id, as a caller does when its timer runs out.
//!
//! ```rust
//! use scxml::interpret::guards_by_text;
//! use scxml::model::{State, Statechart, Transition};
//! use scxml::simulate::Simulator;
//!
//! let chart = Statechart::new("draft", vec![
//!     { let mut s = State::atomic("draft");
//!       s.transitions.push(Transition::new("submit", "review"));
//!       s },
//!     { let mut s = State::atomic("review");
//!       s.transitions.push(Transition::new("approve", "done").with_guard("manager_ok"));
//!       s },
//!     State::final_state("done"),
//! ]);
//!
//! // Every guard holds but `manager_ok`, and every quorum is met.
//! let guards = guards_by_text(|name| name != "manager_ok", |_| true);
//! let mut sim = Simulator::new(&chart, guards);
//! assert_eq!(sim.state(), "draft");
//! assert!(sim.send("submit").is_ok());
//! assert_eq!(sim.state(), "review");
//! assert!(sim.send("approve").is_err());
//! assert_eq!(sim.state(), "review");
//!
//! let mut sim = Simulator::new(&chart, guards_by_text(|_| true, |_| true));
//! sim.send("submit").unwrap();
//! sim.send("approve").unwrap();
//! assert!(sim.is_final());
//! ```

#![cfg(feature = "interpret")]

mod client;
pub use client::Simulator;
