# Wave 5F-33 Evidence: Annotated Plain Accessor Binding Closure and MirLowering Transient-Owner Root Fix

- Date: `2026-12-30`
- Worktree base (`origin/release/1.0.0`): `1e93d6b557`
- Branch: `work/close-accessor-binding-and-transient-promote-wave5f33-20261230`
- Host: `linux-x86_64`, `SIMPLE_FILE_WORKERS=1`, `systemd-run --user --scope -p MemoryMax=5G -p TasksMax=512`, sequential execution, zero Cargo builds, zero phased builds, `version_bump_required: 0`.
- Fresh `--release --features llvm` Rust seed binary:
  - `source_sha`: `f9a48a550f5b0a77c4407c810845ba57d43ecb4a` (from merged PR `#22330`)
  - `sha256`: `40f1ce71eda14b9363f3c0fd716225daa52a8c28b1e134d42f27c5f5ea872854`

## 1. Closure of `seed_jit_annotated_plain_accessor_binding_refused_before_stop_2026-12-24`

### Root Cause and Policy Resolution

- Commit `8bd41b83270` updated `test/fixtures/compiler/seed_group2/empty_accessor/stop_first_annotated.spl` to `val p: i64 = a.first(); print "bad {p}"`, so the Decision 21 oracle tests the runtime stop on an empty array for an annotated plain binding rather than calling an Option method on a non-Option `i64`.
- Policy `SPL-PAT-001` (`config/policy/diagnostic_policy.sdn:179`, `category: correctness`, `exception_policy: forbidden`, `default: deny`) intentionally forbids `.is_some()` / Option methods on a non-Option receiver such as plain `i64`.
- No companion markdown file existed at `doc/08_tracking/bug/seed_jit_annotated_plain_accessor_binding_refused_before_stop_2026-12-24.md`.

### Observed Live Results on Fresh LLVM Seed (`linux-x86_64`)

1. Direct fixture probes on `test/fixtures/compiler/seed_group2/empty_accessor/stop_first_annotated.spl`:
   - `SIMPLE_EXECUTION_MODE=interpreter "$SEED" run test/fixtures/compiler/seed_group2/empty_accessor/stop_first_annotated.spl`: `rc=1`, stdout empty, stderr `error: semantic: first on empty array`.
   - `SIMPLE_EXECUTION_MODE=jit "$SEED" run test/fixtures/compiler/seed_group2/empty_accessor/stop_first_annotated.spl`: `rc=1`, stdout empty, stderr `panic: first on empty array`.
2. Direct `SPL-PAT-001` refusal probes (`val a: [i64] = []; val p: i64 = a.first(); print "{p.is_some()}"`):
   - `SIMPLE_EXECUTION_MODE=interpreter "$SEED" run <tmp>`: `rc=1`, stdout empty, stderr `error: semantic: error[SPL-PAT-001]: Option method 'is_some' requires an optional receiver, found i64`.
   - `SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit "$SEED" run <tmp>`: `rc=1`, stdout empty, stderr `error: SIMPLE_JIT_STRICT: HIR lowering error: Unsupported feature: error[SPL-PAT-001]: Option method is_some requires an optional receiver; found i64`.
3. Spec runs (`SIMPLE_FILE_WORKERS=1 SIMPLE_LIB=src SIMPLE_BINARY="$SEED" "$SEED" test --mode=interpreter --assert-ran --no-session-daemon --sequential --no-db --no-cache <spec>`):
   - Reproducer spec `test/01_unit/bugs/seed_empty_accessor_binding_spec.spl`: `8/8 PASS`, `rc=0` (covers `stop_first_annotated.spl` in both `interpreter` and `jit`).
   - Prevention spec `test/01_unit/bugs/seed_jit_annotated_plain_accessor_prevention_spec.spl`: `4/4 PASS`, `rc=0` (verifies `stop_first_annotated.spl` runtime stop, non-empty plain `i64` binding, `SPL-PAT-001` fail-closed refusal on plain `i64.is_some()`, and optional `i64?.is_some()` acceptance in both `interpreter` and strict `jit`).

## 2. `MirLowering.noalloc_callee_names` Transient-Owner Root Fix

- `MirLowering.noalloc_callee_names: Dict<text, bool>` (`src/compiler/50.mir/mir_lowering_types.spl:1311`) is populated in `src/compiler/50.mir/_MirLowering/provider_metadata.spl` inside per-module transient scopes and later consumed by `boxed_number_rc_v1`.
- Before fix: `test/01_unit/compiler/mir/transient_owner_promotes_every_field_spec.spl` failed `9/10` with `expected [noalloc_callee_names] to equal []`.
- Fix: added `ok = promote_and_release_transient_owner_root(self.noalloc_callee_names) and ok` inside `MirLowering.promote_transient_owner()` in `src/compiler/50.mir/_MirLowering/transient_owner.spl` (body-only 1-line memory-safety fix; `version_bump_required: 0`).
- After fix: `test/01_unit/compiler/mir/transient_owner_promotes_every_field_spec.spl` passes `10/10` (`rc=0`).
