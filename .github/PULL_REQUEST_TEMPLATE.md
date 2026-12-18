## Summary

<!-- What does this change and why? -->

## Type

- [ ] Bug fix
- [ ] New feature
- [ ] Breaking change
- [ ] Documentation
- [ ] Internal cleanup

## Checklist

- [ ] The pull request is against `release/next`
- [ ] `cargo test --all-features` passes
- [ ] `cargo clippy --all-features --all-targets -- -D warnings` passes
- [ ] `cargo fmt --check` passes
- [ ] `scripts/gates/matrix.sh <results-file>` passes, or the groups the change reaches (`--list` names them)
- [ ] `bash scripts/ci/check-docs.sh` passes
- [ ] `CHANGELOG.md` updated under `[Unreleased]` (for user-visible changes)
- [ ] `MIGRATION.md` has a row for each change that breaks code written against the last release
- [ ] Public API changes have doc comments and at least one doc-test
- [ ] New behaviour is covered by tests

## Notes for reviewers

<!-- Anything reviewers should pay particular attention to. -->
