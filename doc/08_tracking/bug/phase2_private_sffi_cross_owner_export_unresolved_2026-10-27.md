# Phase 2: private SFFI helper imports reach the linker undeclared

Canonical ID: `phase2_private_sffi_cross_owner_export_unresolved_2026-10-27`.
Status: VERIFICATION PENDING (2026-12-24: the regression spec passes on both routes; it was never seen failing on an affected compiler, see the last section). The consumers use public owner facades (driver_parse_*_v1) with explicit imports, and that design stays.
Severity: build-blocking. DB reconciliation pending: no admitted full CLI is
available to update the authoritative bug DB in this lane.

## Observed subject and failure

The parent session's user-requested Phase 2 compile-only attempt failed at link
for source `bd7ce676d81a2befaba3ad1b645f0e7d2dc27d5b` in
`/tmp/simple-scv-implementation-wave1-20261027`. Its bootstrap-only producer was
`/tmp/simple-scv-runtime-producer-20261027/build/bootstrap-cranelift/stage3/aarch64-unknown-linux-gnu/stage2-runtime-authority/simple`,
SHA-256 `ea710ff69ddec7c2ad6d1ba3528231bf5461b6e4438c3aaeb586cd731f287cee`.
The producer role is `rust_seed_bootstrap_only`; this is build diagnosis, not
runtime admission or acceptance evidence.

The preserved log is `/tmp/scv-phase2-current-20261027/compile.log`, SHA-256
`13ed2a9f673733738285947d0104db80e1771dce92c0d3f2d78c2ff0cd1f1aa2`.
It identifies exactly seven undeclared globals: `_sffi_env_get`, `_sffi_env_set`,
`_sffi_exit`, `_sffi_stdout_flush`, `_sffi_transient_array_scope_begin`,
`_sffi_transient_array_scope_pause`, `_sffi_transient_array_scope_end`.
Attribution points to the split selected, streaming and retained parser owners.
The compiler reports that HIR resolution returned nothing and `lenient_types`
lowered each missing identifier to a global. Link then fails on those globals.

## Boundary and bounded diagnosis

The helpers were private `@always_inline fn` definitions in
`driver_source_parse_support.spl`, listed in explicit `export` statements and
consumed through `use ...driver_source_parse_support.*`. The same owner's local
calls and other support imports are not in the unresolved set. This establishes
an unsupported private-inline/wildcard export boundary for this producer; it
does not isolate underscore naming, inline metadata, export handling or their
interaction as the compiler root cause. No Rust seed code is changed here.

## Workaround and retirement

Recovery commit for the original split: `7d3126f8608fd430b6f50de4f9c7487ba9b2a02c`.
Introduce normal `pub fn driver_parse_*_v1` owner facades calling the existing
same-module private aliases. Consumers explicitly import the public facades.
Arguments, return/null behavior, ordering and underlying FFI call count remain
unchanged; no extern declaration is copied into a consumer. The affected blocks
carry this canonical ID. The workaround commit is the commit introducing this
report; the parent records its exact SHA with the retry receipt.

Authored regression:
`test/01_unit/compiler/driver/source_parse_public_boundary_spec.spl` checks the
public owner boundary and absence of private aliases/duplicated externs in
consumers. It has not been executed. The decisive retry is the parent's same
Phase 2 compile-only command using its compatible private cache. Acceptance
execution remains deferred by the user until Phase 3 is ready.

Background fix owner: compiler import/export and inline admission. Keep this
bug open until an isolated original-form producer regression demonstrates that
private inline helpers cross an explicitly exported module boundary correctly.
Retire only the linked workaround after that root fix and compatible producer
evidence; a successful public-facade build does not prove the language bug fixed.

Evidence (2026-11-09): test/01_unit/compiler/driver/source_parse_public_boundary_spec.spl pins the decision (public driver_parse_*_v1 facades exist; selected/streaming/retained consumers use explicit imports, no wildcard import, no consumer SFFI aliases). Run from a worktree of this head (CWD=worktree): GREEN outcome=OK executed=1 passed=1; RED with `pub` removed from driver_parse_exit_v1: outcome=ERROR failed=1. Compile retry of the Phase 2 command still pending (hence verification-pending).

## Status 2026-11-25 — stale `@workaround` tags removed (permanent public facade retained)
- The public `driver_parse_*_v1` facades and explicit imports in `driver_source_parse_{support,retained,selected,streaming}.spl` are permanent architecture (pinned by `source_parse_public_boundary_spec.spl`, 1/1 PASS). Replaced the 4 stale `@workaround` comments with normal design comments.

## 2026-12-23: the original form on an admitted Stage 2

`test/fixtures/repro/vpclean_l2/private_original/` has the original form: private `@always_inline` helpers whose names
start with `_sffi_`, an explicit `export` of them, and a consumer in the same directory with `use owner.*`. It was copied
out of `test/`, because an importer below `test/` is exempt from the private import rule.

Compiler: admitted Stage 2, sha256 `12300caf1aed`, source `eefba6a212f`.

| Command | Result |
|---|---|
| `native-build --entry-closure --backend llvm` | exit 0, program prints PASS |
| `compile --format=native --backend=cranelift` | exit 0, program prints PASS |
| the same `compile` with `SIMPLE_STRICT_PRIVATE_IMPORTS=1` | exit 0, program prints PASS |

No log has an undeclared global. The fixture has two of the seven helpers, calls the externs directly, and was never seen
failing on an affected producer. The row stays held until a regression spec builds this form, and a run on an affected
producer fails or the owner accepts the passing run alone.

This record cited an "owner decision 7" for the rule that cross-module private access is an error. No owner document with
that decision was found, so the citation is removed here. Four comments in `driver_source_parse_*.spl` still have it.

## 2026-12-24: regression spec

`test/01_unit/compiler/driver/private_inline_wildcard_native_spec.spl` builds the original form outside `test/` and runs it. It passes
with the admitted Stage 2 S2C and with the own native build of a current Rust seed.

The affected compiler was a Rust seed: its role above is `rust_seed_bootstrap_only`, and the quoted message comes from
`src/compiler_rust/compiler/src/hir/lower/lenient_global_diag.rs`. No affected build is left on the test host. The oldest seed there
(2026-12-05) already builds the form right. The source of the affected one, `bd7ce676d81`, can still be fetched from GitHub.

Open question: is a green run enough without ever seeing the spec fail on an affected compiler?
Results: `doc/08_tracking/evidence/vpclean_l3g_2026-12-24.md`.
