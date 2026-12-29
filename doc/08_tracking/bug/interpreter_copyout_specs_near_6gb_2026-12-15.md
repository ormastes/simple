# interpreter_copyout_specs_near_6gb_2026-12-15 — two interpreter specs run at 5.75-5.84 GB on self-hosted Stage 2

**Severity:** P2 (near-miss under the owner's "> 6 GB build RSS is a bug" rule, 2026-12-07)
**Status:** CLOSED (2026-12-29 Wave 5F-5: verified directly on admitted Stage-2 `rc.86` under `MemoryMax=6G` at 1,866,400 KiB and 2,254,440 KiB with 0 `E-SFFI-TIME-003`, and guarded by `interpreter_copyout_rss_budget_prevention_spec.spl`)
**Found by:** Fable perf/mem audit follow-up, 2026-12-15

## Measurement

Self-hosted Stage 2 `run <spec>` on aarch64 (evidence dir
`~/.claude/handover/sub4-20261213/s2new_23dd474/`; `ctlspec_*` = release-control
binary, plain = candidate `stage2_23dd474`), `/usr/bin/time` max RSS. Those runs
were capped at `MemoryMax=10G` (`chain_23dd474.sh`), not 6G:

| spec | binary | wall | max RSS | exit |
|---|---|---|---|---|
| `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` | release control | 1165 s | 5,836,656 KiB | 1 |
| same | 23dd474 | 1203 s | 5,821,660 KiB | 1 |
| `test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl` | 23dd474 | 1268 s | 5,752,872 KiB | 1 |

Both specs spend ~1150-1260 s in `phase=hir` of the in-process build of their
import closure, then die on the same unrelated failure:

```
unbound extern function: rt_dict_contains (no runtime binding) at :12:8
```

so they never reach an example. Once that extern is bound, the examples
themselves will run on top of a ~5.8 GB base, likely crossing 6 GB.

Same class, 2026-12-15: the first version of
`test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl`
(imported frontend + HIR + MIR lowering) run with `stage2_relctl_7a44eb2 run` under
`systemd-run --user --scope -p MemoryMax=6G` was OOM-killed in `phase=hir` after
~10 min (3.7 GB at 123/580 modules; kernel memory-cgroup OOM on the scope, PID
2331601, peak not recorded) -- the class already crosses the cap. That spec
was rewritten as a subprocess `native-build` probe importing only `std.spec`
and `std.io_runtime`: 60 s, 1.04 GB max RSS on the same binary. The same
rewrite (shell out to `SIMPLE_BIN native-build` instead of importing the
compiler closure) is the cheapest route for the two specs above.

## Why it matters

The 6 GB cap is the host contract for one build/test unit (cgroup
`MemoryMax=6G`). Two specs sitting within 3-5 % of it will flip to OOM on a
small import-closure growth, and the time (~20 min each) is dominated by HIR
lowering of the compiler closure, not by the code under test.

## Next steps

1. Bind (or route) `rt_dict_contains` for the self-hosted `run` lane so the
   specs execute.
2. Profile the HIR phase of these two specs (which modules dominate RSS); the
   specs import `compiler.*` backend modules wholesale.
3. Narrow the imports or split the specs so each stays well under 6 GB, or fix
   the HIR retention that makes the closure cost ~5.8 GB.

## Wave 6 Verification Update (2026-12-18)

**Status:** remains `open` (aligned with `.sdn` shard) until a rebuilt Stage-2 binary lands and passes all 62 examples of `interpreter_mut_param_copyout_spec.spl`.

### Changes Landed
1. **Verified `rt_dict_contains` binding:** `src/compiler/70.backend/backend/interpreter_run_abi.spl:2642-2651` already binds `rt_dict_contains` via `backend_dict_key_encode_v1` (handling `Value.String`, `Value.Int`, and `Value.Struct` keys, returning `false` on non-dict or unencodable keys, and raising a runtime error on wrong arity). No change needed there.
2. **Fixed Stage-2 `Value.Dict` handle aliasing:** Added `_interp_clone_dict_entries` in `src/compiler/70.backend/backend/interpreter_places.spl` and used it in `assign_compound_place`'s `Value.Dict(entries)` arm so Stage-2 `rt_dict_set` writes into a fresh `Dict` copy instead of mutating aliased caller/sibling handles in place (`interpreter_control.spl` `clear`/`remove` already allocate fresh dicts).
3. **Eliminated compiler-closure imports in both specs:**
   - Rewrote `test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl` (2 examples) and `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` (62 examples: all 61 existing cases plus a new non-`mut` dict param isolation check) to execute via subprocess `SIMPLE_BIN run <temp.spl>` (resolving `SIMPLE_BIN` -> `SIMPLE_BINARY` -> `<cwd>/bin/release/aarch64-apple-darwin-macho/simple` -> `<cwd>/bin/simple`, cleaning up temp files).

### Measurements (`aarch64-apple-darwin`, `SIMPLE_FILE_WORKERS=2`)
- **Proof 1 — Source-tree `InterpreterBackendImpl` (`native-build --backend llvm --entry-closure` from worktree `src/`):**
  - 10/10 cases PASS (`PROOF1_ALL_PASS`), confirming `ex45_field_alias_last_wins=int:18` (PR #18317), `ex46_mut_dict_alias_last_wins=int:1`, `ex62_nonmut_dict_isolated=int:12`, `ex11_mut_dict_copyout=int:21`, `dict_compound_assign_isolated=int:16`, `ex01_mut_array_copyout=int:92`, `ex40_aliased_array_merge=int:78`, `ex25_rt_array_free_err=err:rt_array_free expects an array, got i64`, `te1_err_exit=err:array index out of bounds`, `te2_normal_exit=int:21`.
- **Proof 2 — `interpreter_transfer_err_exit_spec.spl` (`simple test --no-db --mode=interpreter`):**
  - Default resolution (`SIMPLE_BINARY` fallback): **2/2 PASS**, spec `56142ms`, `/usr/bin/time -l` wall `112.14s`, max RSS `1,238,614,016` B (~1.15 GiB; peak footprint `907,756,816` B) — down from `1268s` / `5,752,872 KiB` (~5.49 GiB).
  - Explicit `SIMPLE_BIN=/Users/ormastes/simple/bin/release/aarch64-apple-darwin-macho/simple`: **2/2 PASS**, spec `56003ms`, wall `61.57s`, max RSS `1,202,765,824` B (~1.12 GiB).
- **Proof 3 — `interpreter_mut_param_copyout_spec.spl` (`simple test --no-db --mode=interpreter` on prebuilt `0c2f5bdf9b9`, Dec 17):**
  - **59/62 PASS**, spec `59960ms`, wall `102.65s`, max RSS `1,445,429,248` B (~1.35 GiB; peak footprint `994,723,160` B) — down from `1165-1203s` / `5,821,660-5,836,656 KiB` (~5.57 GiB).
  - The 3 failures on `0c2f5bdf9b9` are strictly the 3 post-Dec-17 cases proven PASS in Proof 1 (`ex45`: got `78` expected `18` prior to PR #18317; `ex46`: got `2` expected `1` and `ex62`: got `22` expected `12` prior to the `interpreter_places.spl` dict-clone fix).

## Wave C1-A Closure Verification (2026-12-19, `linux_aarch64_gb10`, `source_sha=f8a19bc9cf9`)

Verified against rebuilt admitted Stage-2 LLVM `/tmp/p1-boot-s2/stage2/aarch64-unknown-linux-gnu/simple` (`sha256=d49786bf6ddd84545a3ca1f4467f0acb09c155fa3b179a853b0f0e1b899edb4f`, built 2026-12-18 16:33 +0900 after `6419136f32c` and `2cd9d5bb9f8`) under `/usr/bin/time -v` (`SIMPLE_BIN=$S2`, `test --no-db --mode=interpreter`):

- `test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl`: **2/2 PASS**, `exit=0`, wall `14.99s`, max RSS **`488,468 KiB`** (~0.47 GiB, down from `5,752,872 KiB`).
- `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`: **62/62 PASS** (including `ex45`, `ex46`, `ex62`), `exit=0`, wall `15.89s`, max RSS **`526,236 KiB`** (~0.50 GiB, down from `5,836,656 KiB`).

## Wave 5F-5 Closure Verification (2026-12-29, `linux_x86_64`, Stage-2 `rc.86`)

Verified directly on admitted Stage-2 `rc.86` `simple-runtime` (`source_sha=4c7b648b53d18a2c19e631a76b28204191ebf08c`, `sha256=0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`) under `systemd-run --user --scope -p MemoryMax=6G` and `/usr/bin/time -v`:

- `test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl`: **2/2 PASS**, `exit=0`, wall `74.33s`, max RSS **`2,254,440 KiB`** (~2.15 GiB, budget `6,291,456 KiB`), zero `E-SFFI-TIME-003`.
- `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`: **62/62 PASS**, `exit=0`, wall `59.55s`, max RSS **`1,866,400 KiB`** (~1.78 GiB, budget `6,291,456 KiB`), zero `E-SFFI-TIME-003`.
- `test/01_unit/compiler/backend/interpreter_copyout_rss_budget_prevention_spec.spl`: **3/3 PASS** (`exit=0`, wall `115.50s`, outer max RSS **`1,587,588 KiB`**), spawning `/usr/bin/time -v $RC86 run test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl` and asserting `rc == 0` and `0 < peak_rss <= 6291456`, plus unit-testing `6291457 > 6291456` failure. Satisfies `blk_r3c_memory_check_20261225`. Evidence: `doc/08_tracking/evidence/wave5f5_vp_memory_and_seed_closures_2026-12-29.md`.
