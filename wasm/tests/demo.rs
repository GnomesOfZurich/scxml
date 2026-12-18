//! The demo offers every example chart: its copies are the examples' bytes,
//! and its page names each one.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// The repository root, one level above this crate.
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the crate sits in the repository")
        .to_path_buf()
}

/// The charts of `dir`, its `*.scxml` and `*.xstate.json` files, by name.
fn charts(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    for entry in std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.expect("a directory entry").path();
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default()
            .to_owned();
        if name.ends_with(".scxml") || name.ends_with(".xstate.json") {
            let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{name}: {e}"));
            out.insert(name, bytes);
        }
    }
    out
}

#[test]
fn the_demo_offers_every_example() {
    let root = root();
    let examples = charts(&root.join("examples"));
    let demo = charts(&root.join("demo/examples"));
    assert!(!examples.is_empty());
    let names: Vec<&String> = examples.keys().collect();
    let copied: Vec<&String> = demo.keys().collect();
    assert_eq!(
        copied, names,
        "demo/examples holds other charts than examples/"
    );
    for (name, bytes) in &examples {
        assert_eq!(
            demo.get(name),
            Some(bytes),
            "demo/examples/{name} differs from examples/{name}"
        );
    }
    let page = std::fs::read_to_string(root.join("demo/index.html")).expect("the demo page reads");
    for name in examples.keys().filter(|n| n.ends_with(".scxml")) {
        assert!(
            page.contains(&format!("'{name}'")),
            "demo/index.html does not offer {name}"
        );
    }
}
