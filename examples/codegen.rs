//! Generate a Rust module from an SCXML chart.
//!
//! The crate has no binary of its own, so this example is the command-line
//! surface of the code generator:
//!
//! ```text
//! cargo run --example codegen --features codegen -- <chart.scxml> [--out <file.rs> [--check]]
//! ```
//!
//! Without `--out` the module is written to standard output. With `--check`
//! nothing is written: the command exits with a failure when the file `--out`
//! names differs from the module generated now, or is missing, so that a
//! build can refuse a checked-in module that its chart no longer gives. The
//! same three calls, `parse_xml`, `resolve` and `codegen::generate`, work from
//! a `build.rs`; see `examples/README.md` for the recipe.

use std::process::ExitCode;

use scxml::codegen::{CodegenOptions, generate};
use scxml::{parse_xml, resolve, validate};

const USAGE: &str = "usage: codegen <chart.scxml> [--out <file.rs> [--check]]";

fn run() -> Result<(), String> {
    let mut chart_path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut check = false;
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--out" => {
                out_path = Some(args.next().ok_or("--out needs a file name")?);
            }
            "--check" => check = true,
            _ if chart_path.is_none() => chart_path = Some(arg),
            _ => return Err(format!("unexpected argument '{arg}'")),
        }
    }
    let chart_path = chart_path.ok_or(USAGE)?;
    if check && out_path.is_none() {
        return Err(format!("--check needs --out <file.rs>; {USAGE}"));
    }

    let xml = std::fs::read_to_string(&chart_path).map_err(|e| format!("{chart_path}: {e}"))?;
    let chart = parse_xml(&xml).map_err(|e| format!("{chart_path}: {e}"))?;
    validate(&chart).map_err(|e| format!("{chart_path}: {e}"))?;
    let label = std::path::Path::new(&chart_path)
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| chart_path.clone());
    let resolved = resolve(&chart).map_err(|e| format!("{chart_path}: {e}"))?;
    let source = generate(&resolved, &CodegenOptions::default().with_source(label))
        .map_err(|e| format!("{chart_path}: {e}"))?;

    match out_path {
        Some(path) if check => {
            let written = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
            if written == source {
                Ok(())
            } else {
                Err(format!(
                    "{path} differs from the module generated from {chart_path}; \
                     run without --check to write it"
                ))
            }
        }
        Some(path) => std::fs::write(&path, source).map_err(|e| format!("{path}: {e}")),
        None => {
            print!("{source}");
            Ok(())
        }
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::FAILURE
        }
    }
}
