#!/usr/bin/env bash
#
# No unsafe code in the library or the bindings. Each crate root forbids it
# in every feature set (#![forbid(unsafe_code)] in src/lib.rs and in
# wasm/src/lib.rs, both required); this check reads the source as well, so
# the rule holds in a build no one ran.
#
# Fails on the keyword `unsafe` followed by a brace, `fn`, `impl`, `extern`
# or `trait`, outside comments, string literals and character literals, in
# any .rs file under src/, wasm/src/ or lsp/src/, and in build.rs,
# wasm/build.rs or lsp/build.rs. A
# message that names the word, such as "contains unsafe character", is a
# string literal and passes.
#
# The bindings and wasm-bindgen: their source holds no unsafe. The code that
# #[wasm_bindgen] expands to comes from an external procedural macro, which
# rustc does not lint as the crate's own, so the forbid at the crate root
# stands; this scan reads the source text, where the attribute is no use of
# unsafe; and the step clippy-wasm32 of scripts/gates/matrix.sh compiles the
# bindings for wasm32 with the forbid and the expansion together.
#
# Usage:
#   scripts/ci/check-unsafe.sh [--root <dir>]
#   scripts/ci/check-unsafe.sh --self-test

set -u

root=$(cd "$(dirname "$0")/../.." && pwd)

# Print "<file>:<line>: unsafe ..." for every use of the keyword before a
# brace, fn, impl, extern or trait in the files read, after blanking every
# comment, string literal and character literal (line breaks kept, so line
# numbers stay true, and a keyword and its brace may stand on two lines).
# The files read: every .rs file under src/, wasm/src/ and lsp/src/, and
# build.rs, wasm/build.rs and lsp/build.rs.
sources() {
  find "$root/src" -name '*.rs' -type f
  [[ -d "$root/wasm/src" ]] && find "$root/wasm/src" -name '*.rs' -type f
  [[ -d "$root/lsp/src" ]] && find "$root/lsp/src" -name '*.rs' -type f
  [[ -f "$root/build.rs" ]] && echo "$root/build.rs"
  [[ -f "$root/wasm/build.rs" ]] && echo "$root/wasm/build.rs"
  [[ -f "$root/lsp/build.rs" ]] && echo "$root/lsp/build.rs"
  return 0
}

find_unsafe() {
  sources | xargs perl -0777 -ne '
    s{ (?<![A-Za-z0-9_])[bc]?r(\#*)".*?"\1 | "(?:\\.|[^"\\])*" | b?'"'"'(?:\\.|[^'"'"'\\])'"'"' | //[^\n]* | /\*.*?\*/ }
     { (my $m = $&) =~ s/[^\n]/ /g; $m }gsex;
    while (/(?<![A-Za-z0-9_])unsafe\s*(?:[\{(]|(?:fn|impl|extern|trait)(?![A-Za-z0-9_]))/g) {
      my $line = 1 + (substr($_, 0, $-[0]) =~ tr/\n//);
      print "$ARGV:$line: unsafe\n";
    }
  ' | sort -t: -k1,1 -k2,2n
}

# Succeeds when the crate root $1 carries #![forbid(unsafe_code)] outside
# comments and strings.
has_forbid() {
  perl -0777 -ne '
    s{ (?<![A-Za-z0-9_])[bc]?r(\#*)".*?"\1 | "(?:\\.|[^"\\])*" | b?'"'"'(?:\\.|[^'"'"'\\])'"'"' | //[^\n]* | /\*.*?\*/ }
     { (my $m = $&) =~ s/[^\n]/ /g; $m }gsex;
    exit(/\#\s*!\s*\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]/ ? 0 : 1);
  ' "$1" 2> /dev/null
}

check() {
  local hits failed=0
  if [[ -z "$(find "$root/src" -name '*.rs' -type f 2> /dev/null)" ]]; then
    echo "no .rs file under $root/src"
    return 1
  fi
  for crate_root in src/lib.rs wasm/src/lib.rs lsp/src/main.rs; do
    if [[ ! -f "$root/$crate_root" ]] || ! has_forbid "$root/$crate_root"; then
      echo "$crate_root does not carry #![forbid(unsafe_code)] (outside comments)"
      failed=1
    fi
  done
  hits=$(find_unsafe)
  if [[ -n "$hits" ]]; then
    echo "unsafe code under src/, wasm/src/ or lsp/src/, or in a build script:"
    printf '%s\n' "$hits" | sed "s|^$root/||"
    failed=1
  fi
  [[ $failed -eq 1 ]] && return 1
  echo "OK: no unsafe code under src/, wasm/src/ or lsp/src/, and src/lib.rs, wasm/src/lib.rs and lsp/src/main.rs forbid it"
}

self_test() {
  local dir failures=0 forbid='#![forbid(unsafe_code)]'
  dir=$(mktemp -d "${TMPDIR:-/tmp}/check-unsafe.XXXXXX") || return 2
  # judge <want> <name> <fragment>: the check on the folder as it stands.
  judge() {
    local want=$1 name=$2 fragment=$3 out rc
    out=$(bash "$0" --root "$dir" 2>&1)
    rc=$?
    if [[ "$want" == pass && $rc -ne 0 ]] || [[ "$want" == fail && $rc -eq 0 ]]; then
      echo "FAIL $name: expected $want, got exit $rc: $out"
      failures=$((failures + 1))
    elif ! grep -qF -- "$fragment" <<< "$out"; then
      echo "FAIL $name: $want as expected, but the output lacks '$fragment': $out"
      failures=$((failures + 1))
    else
      echo "ok   $name ($want)"
    fi
  }
  # expect <want> <name> <fragment> <body>: src/lib.rs holds the forbid attribute and the body,
  # wasm/src/lib.rs and lsp/src/main.rs the forbid attribute.
  expect() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src" "$dir/wasm/src" "$dir/lsp/src"
    printf '%s\n' "$forbid" > "$dir/lsp/src/main.rs"
    printf '%s\n%s\n' "$forbid" "$4" > "$dir/src/lib.rs"
    printf '%s\n' "$forbid" > "$dir/wasm/src/lib.rs"
    judge "$1" "$2" "$3"
  }
  # expect_lib <want> <name> <fragment> <lib.rs text exactly>; wasm/src/lib.rs forbids.
  expect_lib() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src" "$dir/wasm/src" "$dir/lsp/src"
    printf '%s\n' "$forbid" > "$dir/lsp/src/main.rs"
    printf '%s\n' "$4" > "$dir/src/lib.rs"
    printf '%s\n' "$forbid" > "$dir/wasm/src/lib.rs"
    judge "$1" "$2" "$3"
  }
  # expect_lsp <want> <name> <fragment> <lsp/src/main.rs text exactly>; the other two forbid.
  expect_lsp() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src" "$dir/wasm/src" "$dir/lsp/src"
    printf '%s\n' "$forbid" | tee "$dir/src/lib.rs" > "$dir/wasm/src/lib.rs"
    printf '%s\n' "$4" > "$dir/lsp/src/main.rs"
    judge "$1" "$2" "$3"
  }
  # expect_wasm <want> <name> <fragment> <wasm/src/lib.rs text exactly>; src/lib.rs forbids.
  expect_wasm() {
    find "$dir" -mindepth 1 -delete
    mkdir -p "$dir/src" "$dir/wasm/src" "$dir/lsp/src"
    printf '%s\n' "$forbid" > "$dir/lsp/src/main.rs"
    printf '%s\n' "$forbid" > "$dir/src/lib.rs"
    printf '%s\n' "$4" > "$dir/wasm/src/lib.rs"
    judge "$1" "$2" "$3"
  }
  expect fail "an unsafe block" "unsafe code under src/" 'fn f() { unsafe { g() } }'
  expect fail "an unsafe block on its own line" "unsafe code under src/" $'fn f() {\n    unsafe\n    {\n    }\n}'
  expect fail "an unsafe fn" "unsafe code under src/" 'pub unsafe fn f() {}'
  expect fail "an unsafe impl" "unsafe code under src/" 'unsafe impl Send for X {}'
  expect fail "an unsafe extern block" "unsafe code under src/" 'unsafe extern "C" { fn g(); }'
  expect fail "an unsafe trait" "unsafe code under src/" 'unsafe trait T {}'
  expect fail "an unsafe attribute" "unsafe code under src/" $'#[unsafe(no_mangle)]\npub fn f() {}'
  expect fail "an unsafe attribute behind a cfg no CI job turns on" "unsafe code under src/" $'#[cfg(target_arch = "wasm32")]\n#[unsafe(export_name = "f")]\npub fn f() {}'
  expect fail "an unsafe block after a raw byte string ending in a backslash" "unsafe code under src/" $'const B: &[u8] = br"a\\";\nfn f() { unsafe { g() } }\nconst S: &str = "x";'
  expect fail "an unsafe block after a raw C string" "unsafe code under src/" $'const B: &std::ffi::CStr = cr#"a\\"#;\nfn f() { unsafe { g() } }\nconst S: &str = "x";'
  expect pass "the word in a message" "OK" 'fn f() -> &'"'"'static str { "contains unsafe character" }'
  expect pass "the word in a comment" "OK" '// unsafe { is forbidden here'
  expect pass "the word in a block comment" "OK" '/* unsafe fn */ fn f() {}'
  expect pass "the word in a doc comment" "OK" '/// Never write `unsafe { }`.'
  expect pass "the word in a raw string" "OK" 'const S: &str = r#"unsafe { "quoted" }"#;'
  expect pass "the word in a raw byte string" "OK" 'const S: &[u8] = br#"unsafe { "quoted" }"#;'
  expect pass "the forbid attribute" "OK" '#![forbid(unsafe_code)]'
  expect pass "an identifier holding the word" "OK" 'fn unsafe_count() {}'
  expect pass "a lifetime before a string" "OK" 'fn f<'"'"'a>(x: &'"'"'a str) -> &'"'"'a str { "unsafe {" }'
  expect_lib fail "src/lib.rs without the forbid attribute" "does not carry #![forbid(unsafe_code)]" 'fn f() {}'
  expect_lib fail "the forbid attribute only in a comment" "does not carry #![forbid(unsafe_code)]" '// #![forbid(unsafe_code)]'
  expect_lib fail "the forbid attribute only in a string" "does not carry #![forbid(unsafe_code)]" 'const S: &str = "#![forbid(unsafe_code)]";'
  expect_lib fail "deny in place of forbid" "does not carry #![forbid(unsafe_code)]" '#![deny(unsafe_code)]'
  expect_lib pass "the forbid attribute among others" "OK" $'#![warn(missing_docs)]\n#![forbid(unsafe_code)]'
  expect_wasm fail "an unsafe block in the bindings" "wasm/src/lib.rs:2: unsafe" $'#![forbid(unsafe_code)]\nfn f() { unsafe { g() } }'
  expect_wasm fail "wasm/src/lib.rs without the forbid attribute" "wasm/src/lib.rs does not carry #![forbid(unsafe_code)]" 'fn f() {}'
  expect_wasm pass "a wasm_bindgen attribute" "OK" $'#![forbid(unsafe_code)]\n#[wasm_bindgen(js_name = "x")] pub fn f() {}'
  expect_lsp fail "an unsafe block in the language server" "lsp/src/main.rs:2: unsafe" $'#![forbid(unsafe_code)]\nfn main() { unsafe { g() } }'
  expect_lsp fail "lsp/src/main.rs without the forbid attribute" "lsp/src/main.rs does not carry #![forbid(unsafe_code)]" 'fn main() {}'
  find "$dir" -mindepth 1 -delete
  mkdir -p "$dir/src"
  printf '%s\n' "$forbid" > "$dir/src/lib.rs"
  judge fail "no wasm/src/lib.rs" "wasm/src/lib.rs does not carry"
  judge fail "no lsp/src/main.rs" "lsp/src/main.rs does not carry"
  mkdir -p "$dir/wasm/src" "$dir/lsp/src"
  printf '%s\n' "$forbid" | tee "$dir/wasm/src/lib.rs" > "$dir/lsp/src/main.rs"
  printf 'fn main() { unsafe { f() } }\n' > "$dir/build.rs"
  judge fail "an unsafe block in build.rs" "build.rs:1"
  rm -f -- "$dir/build.rs"
  printf 'fn main() { unsafe { f() } }\n' > "$dir/wasm/build.rs"
  judge fail "an unsafe block in wasm/build.rs" "wasm/build.rs:1"
  rm -f -- "$dir/wasm/build.rs"
  printf 'fn main() { unsafe { f() } }\n' > "$dir/lsp/build.rs"
  judge fail "an unsafe block in lsp/build.rs" "lsp/build.rs:1"
  find "$dir" -mindepth 1 -delete
  mkdir -p "$dir"
  judge fail "no source at all" "no .rs file"
  rmdir "$dir"
  echo "$failures failed"
  [[ $failures -eq 0 ]]
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --root) root=$2; shift 2 ;;
    --self-test) self_test; exit $? ;;
    *) echo "unknown argument: $1" >&2; exit 2 ;;
  esac
done

check
