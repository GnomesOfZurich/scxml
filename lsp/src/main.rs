//! A language server for W3C SCXML statecharts, over the `scxml` library.
//!
//! It speaks the Language Server Protocol 3.17 on standard input and output
//! and shows an author what is wrong in a chart and where, and lets them
//! move around it: diagnostics, an outline, the definition of and the
//! references to a state's id, its rename, and what a state is and takes.
//!
//! A document is data. It is read under the library's limits for untrusted
//! input, nothing in it is evaluated, and nothing in it makes the server
//! open a file or a connection: the server knows only the texts the editor
//! sends.

#![warn(missing_docs)]
#![forbid(unsafe_code)]
#![cfg_attr(not(test), deny(clippy::unwrap_used, clippy::expect_used))]

mod code;
mod complete;
mod document;
mod protocol;
mod server;
mod text;
mod wire;

use server::{Flow, Server};
use std::io::{self, BufReader, BufWriter};
use std::process::ExitCode;
use std::sync::mpsc::{TryRecvError, sync_channel};
use std::sync::{Arc, Condvar, Mutex, PoisonError};
use wire::Incoming;

const USAGE: &str = "usage: scxml-lsp [--stdio | --version | --help]

A language server for W3C SCXML statecharts. It speaks the Language Server
Protocol on standard input and output, with --stdio or without.";

/// Messages read ahead of the one being handled, and their bytes: many short
/// ones, or a single one of any length.
const QUEUE: usize = 64;
const QUEUE_BYTES: usize = 16 << 20;

fn main() -> ExitCode {
    for argument in std::env::args_os().skip(1) {
        match argument.to_str() {
            // The transport an editor may name; there is no other.
            Some("--stdio") => {}
            Some("--version") => {
                println!("scxml-lsp {}", env!("CARGO_PKG_VERSION"));
                return ExitCode::SUCCESS;
            }
            Some("--help") => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            _ => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        }
    }
    match run() {
        Ok(code) => code,
        Err(error) => {
            eprintln!("scxml-lsp: {error}");
            ExitCode::FAILURE
        }
    }
}

/// The bytes of the messages in the queue, which its reader keeps within
/// [`QUEUE_BYTES`].
#[derive(Default)]
struct Room {
    taken: Mutex<usize>,
    freed: Condvar,
}

impl Room {
    /// Whether a message of `bytes` may join a queue that holds `taken`. An
    /// empty queue takes any, so that none waits for ever.
    fn fits(taken: usize, bytes: usize) -> bool {
        taken == 0 || taken.saturating_add(bytes) <= QUEUE_BYTES
    }

    /// Waits until the queue has room for `bytes`, and takes it.
    fn take(&self, bytes: usize) {
        let taken = self.taken.lock().unwrap_or_else(PoisonError::into_inner);
        let full = |taken: &mut usize| !Self::fits(*taken, bytes);
        let taken = self.freed.wait_while(taken, full);
        *taken.unwrap_or_else(PoisonError::into_inner) += bytes;
    }

    /// Gives back the room of a message that left the queue.
    fn give(&self, bytes: usize) {
        *self.taken.lock().unwrap_or_else(PoisonError::into_inner) -= bytes;
        self.freed.notify_one();
    }
}

/// The bytes a message takes in the queue.
fn length(message: &io::Result<Incoming>) -> usize {
    match message {
        Ok(Incoming::Body(body)) => body.len(),
        _ => 0,
    }
}

/// Serves until the client ends the session or its input.
///
/// A thread reads the input, so that the server knows whether more messages
/// wait: a document is diagnosed when none does, and a burst of changes is
/// diagnosed once.
fn run() -> io::Result<ExitCode> {
    let (sender, messages) = sync_channel(QUEUE);
    let room = Arc::new(Room::default());
    let queued = Arc::clone(&room);
    std::thread::spawn(move || {
        let mut input = BufReader::new(io::stdin());
        loop {
            let message = wire::read(&mut input);
            let last = !matches!(message, Ok(Incoming::Body(_) | Incoming::TooLong(_)));
            queued.take(length(&message));
            if sender.send(message).is_err() || last {
                break;
            }
        }
    });
    let mut server = Server::new(BufWriter::new(io::stdout()));
    loop {
        let next = match messages.try_recv() {
            Ok(next) => next,
            Err(TryRecvError::Empty) => {
                server.publish()?;
                match messages.recv() {
                    Ok(next) => next,
                    Err(_) => return Ok(ExitCode::FAILURE),
                }
            }
            Err(TryRecvError::Disconnected) => return Ok(ExitCode::FAILURE),
        };
        room.give(length(&next));
        match next? {
            Incoming::Body(body) => {
                if let Flow::Exit(code) = server.handle(&body)? {
                    return Ok(code);
                }
            }
            Incoming::TooLong(length) => server.skipped(length)?,
            Incoming::End => return Ok(ExitCode::FAILURE),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn the_queue_is_bounded_in_bytes() {
        assert!(Room::fits(0, usize::MAX));
        assert!(Room::fits(QUEUE_BYTES - 1, 1));
        assert!(!Room::fits(QUEUE_BYTES, 1));
        assert!(Room::fits(QUEUE_BYTES, 0));

        // One that waits for room goes on once the queue gives some.
        let room = Arc::new(Room::default());
        room.take(QUEUE_BYTES + 1);
        let (sender, taken) = sync_channel(1);
        let waiting = Arc::clone(&room);
        std::thread::spawn(move || {
            waiting.take(2);
            sender.send(())
        });
        room.give(QUEUE_BYTES + 1);
        taken.recv_timeout(Duration::from_secs(60)).unwrap();
        assert_eq!(*room.taken.lock().unwrap(), 2);
    }
}
