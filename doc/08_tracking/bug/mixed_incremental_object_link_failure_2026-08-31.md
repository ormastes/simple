# Mixed incremental-object link failure blocks focused compiler tests

Status: RESOLVED-DISAPPEARED 2026-12-11 (lane sub4-linker) — the required fresh-target
validation ran and passed on aarch64 Linux; the original link failure was a
stale mixed-incremental-cache artefact, not reproducible on a fresh target.
See the 2026-12-11 addendum.

## Evidence

The single bounded 300-second attempt to run the focused JIT symbol-trace
unit did not reach its assertion.  It failed at the Rust test-binary link step
with `rust-lld: error: undefined hidden symbol` errors referencing multiple
`simple_compiler-0758242ea9cfaef2.*.rcgu.o` incremental object variants.

Receipt:
`build/native_probe/phase3-sffi-symbol-trace/receipt-300s.txt`

```text
status=101
SHA-256(test-300s.out)=
6642bb812981ec3dc69c85e6e012497d54b2cd3aff2dca03365329ed7dc347b4
```

The existing 570 MB test binary predates the pending source change; newer
object files were present in the same debug target cache.  The link evidence
therefore indicates incompatible/mixed incremental objects, not a failure of
the new trace assertion or JIT symbol resolution.

## Required validation

Validate the exact focused command in a **fresh, isolated Cargo target
directory** (for example a new `CARGO_TARGET_DIR`), preserving the existing
cache for forensic comparison:

```text
cargo test -p simple-compiler --lib \
  codegen::jit::tests::symbol_trace_groups_private_helper_and_module_qualified_near_match \
  -- --exact --nocapture
```

Only a test-binary link and assertion pass from that fresh target can validate
the pending opt-in JIT diagnostic.  Do not delete or overwrite the current
incremental cache to make the failure disappear.

## Impact

The opt-in `SIMPLE_JIT_SYMBOL_TRACE` diagnostic remains unverified and must
not be committed or used to authorize a Phase3 candidate until the isolated
focused test executes and passes.


## Addendum 2026-11-11 (lane ne15) — BLOCKED on cargo; formerly blocked artifact is now in-tree

Facts established this pass (worktree simple-p3-ne15-20261111, tip
f7640d20a458, fresh seed 46fe8f6b6def):

- The pending opt-in diagnostic landed: `emit_unresolved_symbol_trace` at
  `src/compiler_rust/compiler/src/codegen/jit.rs:523`, gated by
  `SIMPLE_JIT_SYMBOL_TRACE` (`jit.rs:666-667`).
- The exact focused test named in this doc exists in-tree:
  `symbol_trace_groups_private_helper_and_module_qualified_near_match` at
  `src/compiler_rust/compiler/src/codegen/jit_tests.rs:81`, under `mod tests`
  (`jit.rs:834`) — i.e. the doc's `codegen::jit::tests::...` path.
- The environmental precondition (mixed incremental objects under
  `build/native_probe/`) cannot exist in this worktree: it is a fresh
  checkout, `build/` is untracked, and `build/native_probe/` does not exist.

**Not run** (lane constraint — no cargo/rustc): the doc's required validation.

**Exact grant command requested** (run from the repo root of this worktree):

```sh
CARGO_TARGET_DIR=$PWD/build/p3-ne15/cargo-fresh \
  cargo test -p simple-compiler --lib \
  codegen::jit::tests::symbol_trace_groups_private_helper_and_module_qualified_near_match \
  -- --exact --nocapture
```

Expected on grant: test-binary link + assertion pass (the diagnostic and test
are in-tree; the fresh target dir removes the mixed-incremental precondition).
Status stays OPEN until that command executes and passes.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lane ne15: BLOCKED on cargo (link-failure repro needs a cargo-built seed on a native-build-healthy host). No in-lane change.

## Addendum 2026-12-11 — lane sub4-linker: required validation PASSED, resolved-disappeared

Worktree `simple-sub4-linker-bugs`, tip `9a02d81c7974122786461e07a54d0597e67ecff7`
(origin/release/1.0.0). Host `Linux aarch64`. Toolchain: rustc
1.100.0-nightly (574ff7d98 2026-09-14), clang 23.1.0, LLD 23.1.2 (linker =
`clang` per `.cargo/config.toml` `[target.aarch64-unknown-linux-gnu]`, plus
`-fuse-ld=lld`; no GCC). Run under `systemd-run --user --scope -p MemoryMax=10G`.

Command (from `src/compiler_rust`, fresh empty target dir):

```sh
CARGO_TARGET_DIR=<worktree>/build/sub4-bug1/cargo-fresh \
CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C link-arg=--target=aarch64-linux-gnu -C link-arg=-Wl,--export-dynamic -C link-arg=-fuse-ld=lld" \
  cargo test -j 6 -p simple-compiler --lib \
  codegen::jit::tests::symbol_trace_groups_private_helper_and_module_qualified_near_match \
  -- --exact --nocapture
```

Result: test binary linked (`Finished test profile ... in 10m 40s`, no
`undefined hidden symbol`), then

```text
test codegen::jit::tests::symbol_trace_groups_private_helper_and_module_qualified_near_match ... ok
test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 5998 filtered out
CARGO_EXIT=0
```

Log sha256 `3bb1d7f381c5c4af3c373970f7397c215cca5121a5e2a1bb2cec67ff5058c107`
(lane scratch, not committed). The original 2026-08-31 cache
(`build/native_probe/phase3-sffi-symbol-trace`) no longer exists in the main
checkout, so the mixed-object failure itself cannot be re-observed; on a fresh
target it does not occur, which is exactly the record's acceptance condition.
No code change: red->green does not apply (the defect was a stale cache, not
source). `SIMPLE_JIT_SYMBOL_TRACE` diagnostic is now verified by its focused test.

Status is `resolved-disappeared`, not `closed`/`fixed`: no source fix exists,
so there is no reproducer/prevention `_spec.spl` pair for the CU-015
close-evidence gate (`check-bug-close-evidence.shs`) to point at; the
evidence is the passing Rust focused test above.
