//! Text through the lenient JSON, XState and XML parsers, and every chart
//! they return through resolve and the simulator, valid or not: the events
//! of the chart's transitions and the words of the input are sent twice over,
//! and the simulator is reset. Every guard and every quorum holds, so each
//! transition the events name is taken.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml::interpret::guards_by_text;
use scxml::simulate::Simulator;

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let charts = [
        scxml::parse_json(text).ok(),
        scxml::parse_xstate(text).ok(),
        scxml::parse_xml(text).ok(),
    ];
    for chart in charts.iter().flatten() {
        let _ = scxml::resolve(chart);
        let mut events: Vec<&str> = chart
            .iter_all_states()
            .flat_map(|s| s.transitions.iter().filter_map(|t| t.event.as_deref()))
            .take(32)
            .collect();
        events.extend(text.split_whitespace().take(32));
        let mut sim = Simulator::new(chart, guards_by_text(|_| true, |_| true));
        for event in events.iter().chain(events.iter()) {
            let _ = sim.send(event);
            let _ = sim.state();
            let _ = sim.is_final();
        }
        let _ = sim.history();
        let _ = sim.step_count();
        sim.reset();
    }
});
