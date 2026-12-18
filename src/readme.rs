//! Doc-tests for the Rust code blocks of `README.md`, `examples/README.md`,
//! `docs/capabilities.md` and `docs/architecture.md`.
//!
//! With every feature on, the four documents are this module's documentation,
//! so `cargo test --doc --all-features` compiles and runs each of their
//! `rust` blocks, and a block that names a function or type the crate does
//! not have fails to compile. A block that reads files is marked `no_run`
//! and is compiled only. The module exists only under `cfg(doctest)`.
#![cfg_attr(
    all(
        feature = "xml",
        feature = "json",
        feature = "validate",
        feature = "export",
        feature = "rkyv",
        feature = "xstate",
        feature = "interpret",
        feature = "codegen"
    ),
    doc = include_str!("../README.md")
)]
#![cfg_attr(
    all(
        feature = "xml",
        feature = "json",
        feature = "validate",
        feature = "export",
        feature = "rkyv",
        feature = "xstate",
        feature = "interpret",
        feature = "codegen"
    ),
    doc = include_str!("../examples/README.md")
)]
#![cfg_attr(
    all(
        feature = "xml",
        feature = "json",
        feature = "validate",
        feature = "export",
        feature = "rkyv",
        feature = "xstate",
        feature = "interpret",
        feature = "codegen"
    ),
    doc = include_str!("../docs/capabilities.md")
)]
#![cfg_attr(
    all(
        feature = "xml",
        feature = "json",
        feature = "validate",
        feature = "export",
        feature = "rkyv",
        feature = "xstate",
        feature = "interpret",
        feature = "codegen"
    ),
    doc = include_str!("../docs/architecture.md")
)]
