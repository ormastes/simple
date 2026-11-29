# Fabricated-`rt_*` link guard misclassifies weak-but-real definitions — blocks landing

- **Status:** CLOSED (stale — already fixed at tip; pinning spec added 2026-11-29)
- **Severity:** BLOCKER (would break every SimpleOS x86_64 production link)
- **Area:** `src/compiler/70.backend/backend/llvm_native_link.spl`
  (`simpleos_check_no_fabricated_rt_stubs`, ~`:1950`)
- **Filed:** 2026-07-28

## Context

SimpleOS freestanding links have a fail-open defect class: `auto_stubs.c`
fabricates ~4023 **weak** `rt_*` definitions returning `NIL_VALUE`, so an
unimplemented runtime symbol links clean and only corrupts data at runtime. This
shipped a real bug — `rt_array_copy` returned nil in the guest, silently
shredding every array copy. A link-time guard was written to catch the class.
The guard is correct in intent and its design notes are unusually careful
(it deliberately refuses a `rt_simd_` prefix allowlist so that
`rt_engine2d_simd_*` blitters cannot be swallowed). It nevertheless cannot land
in its current form.

## Defect

`simpleos_check_no_fabricated_rt_stubs` builds its set of "real" definitions with
`extract_symbols_nm` (`src/compiler/70.backend/backend/llvm_backend_tools.spl:42`).
That helper **explicitly skips weak symbols**:

    # Skip undefined and weak symbols
    if type_code == "W" or type_code == "w": continue
    if type_code == "V" or type_code == "v": continue

Therefore a symbol that is **weak but has a real body** can never enter the
`real` set. Channel 1 then classifies it as fabricated, because "referenced and
not in `real`" is precisely its fabrication test.

**Weak linkage does not imply fabricated.** `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`
defines real implementations with `__attribute__((weak))`, e.g. at lines
17726 / 17737 / 17745 / 17784: `rt_dma_alloc`, `rt_dma_bytes_to_array`,
`rt_dma_phys_of`, `rt_memset`, plus `rt_memcpy`.

## Evidence

Measured against the exact entry the baseline was derived from,
`build/simpleos_wm_fullscreen_evidence/simpleos_wm_production_desktop.elf`, with
its real user objects in `native-objects-uSdrJr/` (679 objects):

- 699 distinct undefined `rt_*` referenced by the user objects.
- All five weak-real symbols above are in that undefined set — so they reach
  Channel 1's test.
- Disassembly confirms real bodies (frame setup, argument spills, loops, real
  work) — none is a constant-return stub.
- Of the 60 weak `rt_*` bound into the final ELF, 7 survive the allowlist, and
  5 of those are exactly the weak-real symbols; none is in the baseline.
- Estimated Channel-1 fabricated set for this entry: ~272 symbols, of which
  **~271 are not in the 5-row baseline**.

The baseline `config/simpleos_fabricated_rt_baseline.sdn` contains 5 rows, all
for `simpleos_wm_production_desktop.elf`. A missing entry means an **empty**
baseline (maximum strictness). So the guard **refuses the link on the very entry
it was measured against**, and on every other entry as well.

## Root cause of the mismatch

The baseline's documented regeneration procedure and the implementation disagree
about weak symbols. The procedure computes "`rt_*` not defined by
crt0/baremetal_stubs/type_stubs/module_init" using plain `nm`, which **shows**
weak definitions — correctly excluding the weak-real ones and yielding 5 rows.
The implementation uses `extract_symbols_nm`, which **drops** them. The 5-row
baseline was therefore measured under semantics the code does not enforce.

The baseline file says so itself: *"!! INCOMPLETE — MUST BE POPULATED BEFORE THIS
GUARD LANDS !!"*, noting 101 entry points / 186 correctness-class symbols and
that landing as-is "fails every unmeasured entry on its first link".

## Required fix (do NOT weaken the gate)

1. Give the guard its own definition scan that **includes** weak symbols with
   non-trivial bodies, instead of reusing `extract_symbols_nm`. Weakness must not
   be the classifier; the existing body-level predicate
   (`simpleos_trivial_body_rt_symbols`) already encodes the right test —
   classify by disassembled body, never by binding or by name prefix.
2. Re-measure the baseline per entry under the corrected semantics.
3. Only then land, and only then add the riscv32/riscv64 call sites.

Do not disable the check, and do not paper over this by bulk-adding the ~271
symbols to the baseline — the baseline is shrink-only and records pre-existing
debt, never new debt.

## arm64 is a different, less dangerous failure mode

`link_simpleos_arm64` links **no `auto_stubs.c`** — only `crt0.S` plus
`baremetal_stubs.c` (verified: `auto_stubs.c` is compiled only on the x86_64
path, `llvm_native_link.spl:2179`). The arm64 `baremetal_stubs.c` carries several
hundred hand-written `rt_*` bodies.

Consequently arm64 has **no weak nil-stub channel at all**. An unimplemented
`rt_*` there — including `rt_array_copy` — is simply undefined at link time and
**fails the link loudly**. That is a materially different and much safer failure
mode than x86_64's silent nil binding, and it should not be described as the same
defect. The reported audit figures for `arm64/os_entry` are 397 undefined `rt_*`,
188 satisfied by hand-written bodies and 209 by nothing at all; those specific
counts were **not independently reproduced here** (no arm64 `os_entry` build
artifact is present in `build/`) and are recorded as reported.

Note that the arm64 guard call site (`:2088`) shares the same false-positive
mechanism if `baremetal_stubs.c` there also uses `__attribute__((weak))` on real
bodies — this was not measured.

## Related

- `doc/08_tracking/bug/simpleos_riscv64_defsym_unknown_symbol_aliasing_2026-07-28.md`


---

## Lane disposition 2026-11-13 (p3-misc-b)

guard is UNCOMMITTED and must not land as written per in-file status; owner: SimpleOS link-guard lane.

## Resolution 2026-11-29 (p3-wd, stale-closed + pinning spec)

- **Already fixed at tip** (landed in `b81cd5afd72` and follow-ups):
  1. `simpleos_check_no_fabricated_rt_stubs` (`src/compiler/70.backend/backend/simpleos_native_guards.spl:99-240`) now collects defined symbols at any binding including weak definitions via `simpleos_defined_symbols_any_binding` (`src/compiler/70.backend/backend/simpleos_native_symbols.spl:378-431`) and subtracts only constant-return bodies via `simpleos_trivial_body_rt_symbols` (`src/compiler/70.backend/backend/simpleos_native_trivial_body.spl`).
  2. `config/simpleos_fabricated_rt_baseline.sdn` was re-measured under body classification (49 rows for `simpleos_wm_production_desktop.elf`, recovering all 6 weak-real symbols; 5 rows for `simpleos_riscv64_smf_fs.elf`).
  3. All four arch linkers (`x86_64`, `arm64`, `riscv64`, `riscv32`) call `simpleos_check_no_fabricated_rt_stubs` in `src/compiler/70.backend/backend/simpleos_native_linkers.spl:179,454,637,696`.
- **Pinning spec added:** `test/01_unit/compiler/backend/simpleos_weak_real_rt_guard_spec.spl` compiles an `x86_64-unknown-elf` `.o` containing both `__attribute__((weak))` non-trivial `rt_weak_real_probe` and `__attribute__((weak))` constant-return `rt_weak_trivial_probe`, and verifies `simpleos_defined_symbols_any_binding`, `simpleos_trivial_body_rt_symbols`, and `simpleos_check_no_fabricated_rt_stubs` accept the weak-real symbol and refuse the weak-trivial symbol.
- **Verification:** `SIMPLE_LIB=C:/dev/lanes/p3-wd/src C:/dev/keep/seeds/simple-local-20261127l.exe test test/01_unit/compiler/backend/simpleos_weak_real_rt_guard_spec.spl` -> `outcome=OK declared>=1 executed=1 passed=1 failed=0`.
- **Status:** `closed` (stale). Shard `doc/08_tracking/bug/db/simpleos_fabricated_rt_guard_weak_real_false_positive_2026-07-28.sdn` created and sealed.