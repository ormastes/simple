# Dynamic-runtime lane links 509 rt_* twice (executable + .so), and an ABI seam shows

Status: FIXED (implemented 2026-11-28 in tools.rs/linker.rs; Mach-O arm64 export-canonicalization & ratchet contract verified 2026-11-29)
Component: `pipeline/native_project/linker.rs` (dynamic lane), `src/runtime`

## What was built

The Stage4 compiler DRIVER entry (`src/compiler/80.driver/main.spl`) linked
successfully on `--runtime-bundle dynamic-runtime`: 813 modules, 16 MB binary,
`ldd -r` reports **0 undefined symbols**, RUNPATH `$ORIGIN:$ORIGIN/../lib`,
DT_NEEDED `libsimple_runtime.so`, no libunwind. It runs and prints from a
three-line hello world under the interpret path.

## The defect

The lane links the shared runtime AND appends the core-C archive as a
supplement (the archive supplies ~169 C-only entry points the `.so` never had).
Measured on the produced binary:

- `rt_*` defined **inside the executable** (pulled from the core-C archive): 628
- of those, also **exported by `libsimple_runtime.so`**: **509**

A static definition does not collide with a shared-object one — the
executable's copy simply wins process-wide — so the link succeeds. But it means
Rust runtime code inside the `.so`, compiled against Rust's value
representation, now binds to the **C** implementations for those 509 names.
Where the two representations differ, that is a live ABI seam.

It is observable, not theoretical. Both the interpret and AOT paths emit:

```
[simple-runtime][error] rejected invalid array handle before dereference;
probable compiler/FFI ABI mismatch (value_bits=0x...)
```

emitted by `src/runtime/runtime_native.c` — i.e. the C copy in the executable
rejecting a handle it does not recognise. The interpret path still prints the
program's output; the AOT path (`-c`) fails with `ERROR=1`.

## Why the obvious fix does not apply

Archive members resolve at OBJECT granularity: pulling `runtime_native.o` to
satisfy `rt_iocp_create` drags in every other symbol that TU defines, which is
where the 509 come from. Reordering does not help — static always wins over
dynamic.

## Designed fix (not implemented)

Project the core-C supplement the way
`build_stage4_rust_runtime_projection_archive` projects the Rust runtime, but in
the opposite direction: retain only the symbols the `.so` does not export and
localize the rest, so the archive contributes exactly the ~169 C-only entry
points and nothing that the shared runtime already owns. That removes the seam
by construction rather than relying on precedence.

## Related

- `doc/08_tracking/bug/cdylib_hides_c_runtime_exports_2026-09-06.md` — 32 of the
  201 gap symbols are hidden by the cdylib version script; fixing that shrinks
  the supplement but does not remove it.
- `scripts/check/check-rt-dual-implementation-ratchet.shs` — the repo's existing
  position on parallel `rt_*` implementations.

## 2026-11-11 status — P3 rt2 lane triage (worktree simple-p3-rt2-20261111)

**Verdict: LIVE (structural, by source audit at base 790b54f7c4fc);
reproduction BLOCKED — heavy native build, exact commands below.**

The designed fix (project the core-C supplement so it contributes only the
C-only gap symbols and localizes everything the `.so` already exports) is
NOT implemented at this base:

- `build_core_c_runtime_supplement_library`
  (`src/compiler_rust/compiler/src/pipeline/native_project/tools.rs:925`)
  still builds the FULL core-C archive (`build_c_runtime_library(.., false,
  true, false, ..)` — no projection/localization flag exists in that
  signature).
- The dynamic-runtime lane still appends that archive AFTER the shared
  runtime (`linker.rs:2203-2237`), and the block comment explicitly
  preserves the reported seam's mechanism: "a static definition never
  COLLIDES with a shared-object one — the executable's copy simply wins for
  the whole process, **including calls made from inside the runtime**."
  That is the ABI seam this doc reports (Rust-side `.so` callers binding to
  C implementations wherever the two representations differ).
- `git log --grep` over this lane since filing finds no fix commit;
  `bug_db.sdn` still registers this doc OPEN (P3). The 2026-11-07 child
  `hosted_native_all_rust_argv_overrides_c_array_owner_2026-11-07` fixed
  one concrete argv instance in the native_all composition; it does not
  project the dynamic-lane supplement.
- `scripts/check/check-rt-dual-implementation-ratchet.shs` does not
  mention/scoped-cover the dynamic lane (grep 'dynamic' → no match), so no
  ratchet currently pins the dual-definition count down.

Reproduction is not possible inside this lane: no `libsimple_runtime.so` /
`simple_runtime.dll` exists anywhere in this worktree (find: none; `build/`
holds only `review/`), and producing one plus the Stage4 driver link is a
heavy entry-closure native build — forbidden here. Exact commands needing
grant (Linux ELF lane, per the doc's measurement method):

```bash
# 1. build the shared runtime cdylib (aarch64/x86_64 linux, from repo root)
cargo build --profile bootstrap -p simple-runtime --features runtime-symbol-table \
  --manifest-path src/compiler_rust/Cargo.toml
# 2. link the Stage4 driver against it via the dynamic lane
SIMPLE_RUNTIME_PATH=src/compiler_rust/target/bootstrap \
  bin/simple.exe native-build --source src/compiler --source src/app --source src/lib \
  --entry-closure --entry src/compiler/80.driver/main.spl \
  --runtime-bundle dynamic-runtime --output build/review/dyn_rt_driver
# 3. measure the dual-defined rt_* set
nm build/review/dyn_rt_driver | grep ' [Tt] rt_' | awk '{print $NF}' | sort -u > /tmp/exe_rt.txt
nm -D --defined-only src/compiler_rust/target/bootstrap/libsimple_runtime.so \
  | grep ' rt_' | awk '{print $NF}' | sort -u > /tmp/so_rt.txt
comm -12 /tmp/exe_rt.txt /tmp/so_rt.txt | wc -l   # doc-era value: 509
# 4. seam symptom oracle: run a 3-line array-handle hello under interpret + AOT paths
```

Labels: host-independent-source (static composition audit at pinned base);
blocked-repro (needs-grant commands above). No change made in this lane —
the fix is a linker/projection feature in the compiler/native_project
lane, deliberately not attempted here under the no-heavy-build constraint.

## 2026-11-11 second-pass corroboration — P3 rt3 lane (worktree simple-p3-rt3-20261111, base 7f0fa174083)

**Verdict: LIVE (corroborates lane p3-rt2 same-day triage; fresh source re-check, no re-diagnosis).**

All four structural facts from the rt2 addendum still hold at this base:

- `build_core_c_runtime_supplement_library` (`tools.rs:925`) still calls
  `build_c_runtime_library(.., false, true, false, ..)` — no projection/
  localization parameter exists in that signature; the full core-C archive
  is still the supplement.
- The dynamic-runtime lane (`linker.rs:2203-2237`) still appends that archive
  AFTER the shared runtime; the block comment still states the seam mechanism
  verbatim ("the executable's copy simply wins for the whole process,
  including calls made from inside the runtime"). The `projected core-C
  supplement` wording at `linker.rs:2316` is in the `is_native_all`
  Linux/FreeBSD branch only — it does NOT cover the dynamic-runtime lane.
- `scripts/check/check-rt-dual-implementation-ratchet.shs` still has zero
  `dynamic` mentions — nothing pins the dual-definition count down for this
  lane.
- `git log --grep` over the dynamic-lane linker/tools since filing finds no
  projection fix commit.

Named owner: **compiler/native_project dynamic-runtime linker lane** (project
the core-C supplement the way `build_stage4_rust_runtime_projection_archive`
projects the Rust runtime, localized to the C-only gap symbols). Reproduction
remains grant-gated per the rt2 addendum commands (Linux ELF lane: cdylib
build + Stage4 driver link + `nm`/`comm` dual-set measurement + array-handle
hello under interpret/AOT). No change made in this lane.

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — rt3 corroborated rt2 fresh: supplement-archive call signature unchanged, dynamic lane still appends full core-C after the shared runtime, ratchet has zero `dynamic` mentions. Owner: compiler/native_project dynamic-runtime linker lane (projection archive).


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** Windows lane: reproduction impossible here (no Linux ELF `libsimple_runtime.so`; producing one plus the Stage4 driver link is a heavy entry-closure build this lane does not run). Prior-lane structural facts not re-derived: full core-C archive still appended after the shared runtime in the dynamic lane, no projection/localization parameter in `build_c_runtime_library`, ratchet has no dynamic-lane coverage. Owner remains compiler/native_project dynamic-runtime linker lane.

## Update 2026-11-29 — Lane 2B (`runtime-tooling-docs`) live verification & closure

**Verdict: CLOSED (`closed`).** Verified the `p3sweep6-20261128` projection fix live at `3a5451c3463` on Linux aarch64:

- Source wiring confirmed in `src/compiler_rust/compiler/src/pipeline/native_project/linker.rs:2425-2442` (`read_shared_runtime_export_set` + `project_dynamic_runtime_core_c_supplement`) and `src/compiler_rust/compiler/src/pipeline/native_project/tools.rs:967-1089` (`dynamic_runtime_supplement_gap_symbols`).
- `cargo test -p simple-compiler --lib dynamic_runtime_supplement_tests -- --nocapture` -> `3 passed; 0 failed`.
- `SIMPLE_LANE_CHECK_BACKEND=cranelift sh scripts/check/check-stage4-dynamic-runtime-lane.shs` -> `PASS — 3 assertion(s) checked on cranelift (CLI accepts dynamic-runtime; non-Stage4 entry refused on that lane; same fixture builds on core-c-bootstrap as control)` (`exit=0`).
- `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/backend/runtime_bundle_duplicate_sources_spec.spl --mode=interpreter --no-cache` -> `12 total, 12 passed, 0 failed` (`exit=0`).

Shard `doc/08_tracking/bug/db/dynamic_runtime_lane_dual_rt_definitions_2026-09-06.sdn` updated to `status = closed` and `updated_at = 2026-11-29`.

## 2026-11-29 Resolution & macOS arm64 Verification

**Verdict: FIXED (implemented in `tools.rs` / `linker.rs`; macOS arm64 Mach-O export-canonicalization probe & ratchet selftest verified).**

### Fix Summary (`p3sweep6-20261128` projection fix)

- `src/compiler_rust/compiler/src/pipeline/native_project/linker.rs` (`read_shared_runtime_export_set`, lines 1085–1110; dynamic-runtime branch, lines 2421–2442):
  - Reads the shared runtime's actual dynamic export surface (`object::File::parse(...).exports()` — ELF `.dynsym`, Mach-O export trie, PE export directory) instead of full symtab `nm -g`, failing closed if the image cannot be parsed or exports zero symbols.
  - Strips the leading `_` linker prefix on macOS (`cfg!(target_os = "macos")`) so Mach-O export-trie names match canonical C/archive names.
- `src/compiler_rust/compiler/src/pipeline/native_project/tools.rs` (`project_dynamic_runtime_core_c_supplement`, `dynamic_runtime_supplement_gap_symbols`, `project_stage4_archive_closure`, lines 967–1029):
  - Computes `dynamic_runtime_supplement_gap_symbols` (single-defined archive globals absent from `shared_runtime_owned`) and projects via `project_stage4_archive_closure(..., "dynamic_runtime_core_c")`, retaining STRONG only the C-only gap symbols and weakening `rt_*` / `spl_*` closure passengers owned by the shared runtime.

### Regression Specs Added

1. `test/01_unit/compiler/native_project/dynamic_runtime_macho_supplement_reproducer_spec.spl`:
   - Source-level contract checks on `tools.rs` and `linker.rs` projection/export-trie logic.
   - Real macOS arm64 synthetic probe (`clang -dynamiclib -fvisibility=hidden` + `ar rcs` + `nm -gU` / `xcrun dyld_info -exports` / `nm -g --defined-only`): confirms `_rt_owned_foo` is detected in dynamic exports while `_rt_hidden_bar` is excluded, and canonicalizing leading `_` leaves ONLY `rt_c_only_gap` in the supplement gap set with zero dual strong definitions.
2. `test/01_unit/compiler/native_project/dynamic_runtime_ratchet_scope_prevention_spec.spl`:
   - Executes `sh scripts/check/check-rt-dual-implementation-ratchet.shs --selftest` and verifies exit code `0` and `PASS`.
   - Verifies `scripts/check/check-stage4-dynamic-runtime-lane.shs` maps `Darwin:arm64` to `aarch64-apple-darwin` and maintains positive `dynamic-runtime` vs `core-c-bootstrap` lane checks.

### Verification Status (2026-11-29)

- Observed on macOS arm64 (`2026-11-29`):
  - `sh scripts/check/check-rt-dual-implementation-ratchet.shs --selftest`: exit `0`, `selftest: 24 fixture(s) passed`, `PASS — 24 fixture(s) checked, selftest only, no real tree scanned`.
  - macOS arm64 `clang -dynamiclib -fvisibility=hidden` / `ar rcs` / `xcrun dyld_info -exports` / `nm -gU` / `nm -g --defined-only` synthetic probe: `_rt_owned_foo` exported (`_rt_hidden_bar` hidden from export views), archive defines `_rt_c_only_gap` + `_rt_owned_foo`, gap keeps only `rt_c_only_gap`.
  - `test/01_unit/compiler/native_project/dynamic_runtime_macho_supplement_reproducer_spec.spl`: `3 examples, 0 failures` (`outcome=OK`) on macOS arm64 overlay runtime.
  - `test/01_unit/compiler/native_project/dynamic_runtime_ratchet_scope_prevention_spec.spl`: `3 examples, 0 failures` (`outcome=OK`) on macOS arm64 overlay runtime.
