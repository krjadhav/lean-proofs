//! Differential test: mirror of the Lean circuit-breaker transition
//! function. Generates random schedules, replays them against the Lean
//! `cb-trace` executable, and compares full visited-state traces.
//!
//! Usage: cb-diff-test <path-to-cb-trace> <num-traces>

use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Instant;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Closed(u64),
    Opened(u64),
    HalfOpen,
}

#[derive(Clone, Copy, Debug)]
enum Event {
    Success,
    Failure(u64),
    Tick(u64),
    ProbeSuccess(u64),
    ProbeFailure(u64),
}

impl Event {
    fn render(self) -> String {
        match self {
            Event::Success => "success".to_string(),
            Event::Failure(t) => format!("failure {t}"),
            Event::Tick(t) => format!("tick {t}"),
            Event::ProbeSuccess(t) => format!("probeSuccess {t}"),
            Event::ProbeFailure(t) => format!("probeFailure {t}"),
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Config {
    threshold: u64,
    timeout: u64,
}

fn step(cfg: Config, s: State, e: Event) -> State {
    match (s, e) {
        (State::Closed(_), Event::Success) => State::Closed(0),
        (State::Closed(failures), Event::Failure(time)) => {
            if failures + 1 >= cfg.threshold {
                State::Opened(time)
            } else {
                State::Closed(failures + 1)
            }
        }
        (State::Opened(opened_at), Event::Tick(time)) => {
            if time.saturating_sub(opened_at) >= cfg.timeout {
                State::HalfOpen
            } else {
                State::Opened(opened_at)
            }
        }
        (State::HalfOpen, Event::ProbeSuccess(_)) => State::Closed(0),
        (State::HalfOpen, Event::ProbeFailure(time)) => State::Opened(time),
        (s, _) => s,
    }
}

/// Mirror of the Lean `simulate`: initial state plus every visited state.
fn simulate(cfg: Config, events: &[Event]) -> Vec<State> {
    let mut states = vec![State::Closed(0)];
    let mut s = State::Closed(0);
    for &e in events {
        s = step(cfg, s, e);
        states.push(s);
    }
    states
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn gen_schedule(rng: &mut Rng) -> Vec<Event> {
    let len = rng.below(41);
    (0..len)
        .map(|_| match rng.below(5) {
            0 => Event::Success,
            1 => Event::Failure(rng.below(17)),
            2 => Event::Tick(rng.below(17)),
            3 => Event::ProbeSuccess(rng.below(17)),
            _ => Event::ProbeFailure(rng.below(17)),
        })
        .collect()
}

fn state_json(s: State) -> String {
    match s {
        State::Closed(f) => format!("{{\"state\": \"closed\", \"payload\": {f}}}"),
        State::Opened(t) => format!("{{\"state\": \"opened\", \"payload\": {t}}}"),
        State::HalfOpen => "{\"state\": \"halfOpen\", \"payload\": 0}".to_string(),
    }
}

fn trace_json(cfg: Config, events: &[Event]) -> String {
    let items: Vec<String> = simulate(cfg, events).iter().map(|&s| state_json(s)).collect();
    format!("[{}]", items.join(", "))
}

// Minimal JSON parsing for the fixed schema produced by cb-trace:
// an array of {"state": <string>, "payload": <number>}.
fn parse_trace(line: &str) -> Option<Vec<State>> {
    let mut out = Vec::new();
    let mut cursor = 0;
    while let Some(off) = line[cursor..].find("\"state\"") {
        let marker = cursor + off;
        let rest = &line[marker + "\"state\"".len()..];
        let name = rest
            .trim_start_matches(|c: char| c == '"' || c == ':' || c.is_whitespace())
            .split('"')
            .next()?;
        let payload_pos_in_rest = rest.find("payload")?;
        let num_start_in_rest = rest[payload_pos_in_rest..]
            .find(|c: char| c.is_ascii_digit())?
            + payload_pos_in_rest;
        let num_str: String = rest[num_start_in_rest..]
            .chars()
            .take_while(|c| c.is_ascii_digit())
            .collect();
        let payload: u64 = num_str.parse().ok()?;
        out.push(match name {
            "closed" => State::Closed(payload),
            "opened" => State::Opened(payload),
            "halfOpen" => State::HalfOpen,
            _ => return None,
        });
        cursor = marker + "\"state\"".len() + num_start_in_rest + num_str.len();
    }
    Some(out)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let exe = args.get(1).map(String::as_str).unwrap_or("cb-trace");
    let n: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(10000);

    let mut rng = Rng(0x9E3779B97F4A7C15);
    // Fixed config plus random batches covering a spread of configs.
    let mut batches: Vec<(Config, Vec<Vec<Event>>)> = vec![(
        Config { threshold: 3, timeout: 5 },
        Vec::new(),
    )];
    for _ in 0..8 {
        let cfg = Config { threshold: 1 + rng.below(6), timeout: 1 + rng.below(9) };
        batches.push((cfg, Vec::new()));
    }

    let per_batch = n / batches.len() as u64;
    let num_batches = batches.len() as u64;
    for (bi, batch) in batches.iter_mut().enumerate() {
        let count = if bi as u64 == num_batches - 1 {
            n - per_batch * (num_batches - 1)
        } else {
            per_batch
        };
        for _ in 0..count {
            batch.1.push(gen_schedule(&mut rng));
        }
    }

    let mut input = String::new();
    for (cfg, schedules) in &batches {
        input.push_str(&format!("config {} {}\n", cfg.threshold, cfg.timeout));
        for sched in schedules {
            if sched.is_empty() {
                input.push_str("#\n");
            } else {
                input.push_str(
                    &sched.iter().map(|e| e.render()).collect::<Vec<_>>().join(" "),
                );
                input.push('\n');
            }
        }
    }

    let t0 = Instant::now();
    let mut child = Command::new(exe)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("failed to spawn cb-trace");
    {
        let stdin = child.stdin.as_mut().expect("stdin");
        stdin.write_all(input.as_bytes()).expect("write stdin");
    }
    drop(child.stdin.take());
    let output = String::from_utf8(child.wait_with_output().expect("wait").stdout)
        .expect("utf8");
    let lean_ms = t0.elapsed().as_millis();

    let t1 = Instant::now();
    let rust_expected: Vec<String> = batches
        .iter()
        .flat_map(|(cfg, schedules)| {
            schedules.iter().map(move |s| trace_json(*cfg, s))
        })
        .collect();
    let rust_ms = t1.elapsed().as_millis();

    let lean_lines: Vec<&str> = output.lines().filter(|l| !l.is_empty()).collect();
    assert_eq!(
        lean_lines.len(),
        rust_expected.len(),
        "line count mismatch: lean {} vs rust {}",
        lean_lines.len(),
        rust_expected.len()
    );

    let mut mismatches = 0u64;
    for (i, (got, want)) in lean_lines.iter().zip(rust_expected.iter()).enumerate() {
        let parsed = parse_trace(got).unwrap_or_else(|| panic!("unparseable line {i}: {got}"));
        let want_parsed =
            parse_trace(want).unwrap_or_else(|| panic!("unparseable expectation {i}"));
        if parsed != want_parsed {
            mismatches += 1;
            if mismatches <= 5 {
                eprintln!("MISMATCH trace {i}:\n  lean: {got}\n  rust: {want}");
            }
        }
    }

    println!("traces:            {n}");
    println!("mismatches:        {mismatches}");
    println!("lean cb-trace:     {lean_ms} ms total, {:.2} ms per 10k traces",
        lean_ms as f64 * 10000.0 / n as f64);
    println!("rust mirror:       {rust_ms} ms total, {:.2} ms per 10k traces",
        rust_ms as f64 * 10000.0 / n as f64);
    if mismatches > 0 {
        std::process::exit(1);
    }
}
