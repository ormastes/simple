# Stage 3 SCV inventory noncanonical; stage 2 compiler SEGV on struct push

- **Date:** 2026-09-20
- **Status:** wait-verify — triaged 2026-11-11 (lane boot14). **Section 2 (Stage-2 struct-push
  SEGV): FIXED (PR #1144).** **Section 1 (SCV inventory noncanonical sort): fix implemented
  and interpreter-verified** (sort rewritten to a stable bytewise merge sort; regression
  specs pass 9/9 and 3/3, seed-smoke) — end-to-end FreeBSD Stage-2→Stage-3 cold-init remeasure
  is **BLOCKED (stage-chain probe)**, needs a stage3-capable binary.

## Triage 2026-11-11 (lane boot14) — Sec.2 FIXED; Sec.1 fix verified in-tree, end-to-end BLOCKED

Verdict: **Section 2 = FIXED (PR #1144).** **Section 1 = fix implemented + interpreter-verified;
end-to-end stage-3 cold-init remeasure BLOCKED.** Kept OPEN for that remeasure.

Evidence gathered this session (seed-smoke, build-commit `46fe8f6b6def`):
- The sort is rewritten in-tree: `compile_source_inventory_sort_v1`
  (`src/lib/scv/compile_source_inventory_core.spl:399`) is now a **stable bottom-up merge
  sort** (O(n log n), one n-sized buffer per pass, already-ordered fast path) using the
  dedicated bytewise comparator `compile_source_inventory_identity_cmp_v1` (:388,
  `byte_at`/`byte_len` — no pointer/address compare), replacing the old O(n²) insertion sort
  over raw `<` on a struct field read out of an array. Both defect facets (non-determinism and
  quadratic RSS) are addressed.
- Regression specs pass (seed-smoke 2026-11-11): `compile_source_inventory_cold_spec.spl`
  **9/9** (cold/order-independent application yields the same canonical encoded bytes as
  sequential — exercises the sort) and `compile_source_inventory_verified_digest_spec.spl`
  **3/3** (decode rejects `inventory-noncanonical` row order).
- Section 2 (struct-push SEGV) remains FIXED per PR #1144.

Exact grant command (non-Windows host, FreeBSD/aarch64 stage3-capable binary) — remeasure
the FreeBSD Stage-3 cold-init that originally produced `inventory-noncanonical`:
```
sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted=<output> --bootstrap-receipt=<stage3 planner receipt>
```
with the checker's env plus `SIMPLE_SCV_INVENTORY_COLD_INIT=1`, then confirm the written
`<sha>.inventory` passes the read-back `encode(decode(file)) == file` round-trip.
- **Area:** the pure-Simple Stage 2 compiler (self-hosted codegen), SCV compile-source inventory (`src/lib/scv/compile_source_inventory.spl`)

## 1. Stage 3 SCV admission: `git-event-apply:inventory-noncanonical`

**Where it was seen:** the FreeBSD 14.4 amd64 QEMU guest (TCG, `-cpu max`, 32 GB RAM). Source was `0d0a78f7cbf` plus the lane fixes. Stage 2 was admitted, and the Stage 3 resume ran with `SIMPLE_SCV_INVENTORY_COLD_INIT=1`.

**What happened:**
- The cold-init inventory ran for about 2.5 h in a single process and peaked at **28.4 GB RSS**. A 16 GB VM OOM-killed it at 12.5 GB.
- It then wrote `build/scv/source-inventory/generations/<sha>.inventory`: generation 16796, 16,796 rows, all rows unique, and every digest a valid 64-hex value.
- Reading that file back failed the round-trip check (`compile_source_inventory_decode_v1`: `encode(decode(file)) != file`), with `inventory-noncanonical`.

**Evidence:** 1,881 adjacent row pairs are not in byte order. For example, `src/app/audit/ffi_analyzer.spl` is stored before `src/app/__init__.spl`, although `_` (0x5F) sorts before `a` (0x61). The encoder sorts with `compile_source_inventory_sort_v1`, an insertion sort using `item.source_identity < sorted[cursor - 1].source_identity` and `sorted[cursor] = sorted[cursor - 1]` over a `[CompileSourceInventoryEntryV1]`. The Stage 2-compiled code therefore produced an order that a second sort does not reproduce.

**Ruled out:** a plain `text <` between two struct fields, or two locals, compiled by the same Stage 2 compiler is bytewise-correct (probe `field-lt: bytewise-ok`, `local-lt: bytewise-ok`). The fault is somewhere else in the sort path, such as array-of-struct element assignment or aliasing.

**Suspected link to the 28 GB peak:** the sort is O(n²), with about 141M comparisons for 16,796 entries. If element stores copy the array, the RSS growth would follow.

## 2. Stage 2 compiler SEGV compiling a struct push

This minimal program crashes the Stage 2 compiler in `native-build`, right after `monomorphize`, with rc 139:

```simple
struct Entry:
    source_identity: text
    n: i64

fn main():
    var items: [Entry] = []
    items = items.push(Entry("a", 1))
    print(items[0].source_identity)
```

It reproduces on:
- the FreeBSD guest's Stage 2 (source `0d0a78f7cbf`, 2026-09-19);
- a **Linux aarch64** Stage 2 built 2026-09-14 (`simple-native1/build/bootstrap-native1a`), in 0.7 s.

It is therefore a general self-hosted-compiler bug, not a FreeBSD one.

## Reproduction (fast, native)

Run from a repo root:

```sh
env SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_PACKAGE_INDEX_COLD_INIT=1 \
  <stage2>/simple native-build --backend llvm --threads 1 --cache-dir /tmp/c \
  --mode dynload -o /tmp/p build/<dir>/main.spl
```

## Update 2026-09-20 12:05 — the sort is NON-DETERMINISTIC

Bug 2 is fixed (PR #1144) and Stage 2 was rebuilt with the fix. Bug 1 survives
unchanged, so the two are independent.

The decisive measurement: two Stage 3 cold-init runs over the **same** tree
produced **different** inventory files — same 6,314,157 bytes and same 16,796
rows, but different content, with **1,881** out-of-order adjacent pairs in the
first run and **1,897** in the second. A deterministic-but-wrong sort would have
produced the same file twice and matched on read-back. It does not.

That is why the read-back fails: `encode(decode(file))` sorts a second time and
reaches a different order than the file holds.

Likely cause, from the same investigation:
`stage2_compiled_program_returned_array_len_zero_2026-09-20.md` records that in
Stage-2-compiled programs a struct's `text` field read out of an array prints a
POINTER rather than the text. If `sorted[cursor - 1].source_identity` yields a
pointer-like value, `<` compares addresses, and the result depends on where the
allocator happened to place each string — non-deterministic between runs, and
partially ordered within one.

The narrow test to write first: build an array of structs holding text, sort it
with `compile_source_inventory_sort_v1`'s exact shape, print each
`entry.source_identity` and the comparison results, and check that reading the
field out of the array yields text, not an address.

## Next steps
- Fix bug 2 with this fixture as the red test, then check whether the same array-of-struct store/alias defect explains bug 1.
- Re-run the FreeBSD Stage 3 resume: `sh scripts/bootstrap/bootstrap-from-scratch.sh --resume-stage3-from-admitted=… --bootstrap-receipt=…` with the checker's env plus `SIMPLE_SCV_INVENTORY_COLD_INIT=1`.
- Size `QEMU_MEM` from the post-fix Stage 3 peak. The current default of 8 GB cannot hold the 28.4 GB measured here.

## Update 2026-09-22 — admitted Stage 2 still reproduces the SCV failure

The FreeBSD 14.4 QEMU guest resumed Stage 3 from its admitted Stage 2 receipt
with `SIMPLE_SCV_INVENTORY_COLD_INIT=1` and eight native-build threads. The
compiler ran for about 2 h 50 min, reached about 26.3 GiB RSS, and failed with
`SCV-E-ADMISSION: git-event-apply:inventory-noncanonical`. The Stage 3 status
receipt says `status=fail`, `shell_exit_status=1`; no Stage 3 compiler was
admitted. Guest memory was 32 GiB, with a temporary 4 GiB disk-backed swap
device added when free memory became low. That swap device was removed after
the failed build.

The immutable failed inventory is
`build/scv/source-inventory/generations/7c34dc92d3ae782490417c29f901089048534dfbb73bb0a13078c1b3238597bb.inventory`.
Its SHA-256 matches its filename. It has 16,802 distinct seven-field rows,
generation 16,802, and **1,886 adjacent bytewise lexical inversions**. The
header count, row widths, numeric byte counts, and absence of NUL/CR bytes
were checked separately. This confirms the same bug on the newer admitted
compiler (`c2c88d0af3f495d0902b3c21550c3a0b5edbc2438cf44d03991346902f252cf6`),
without attributing it to the text comparator or array mutation yet.

An isolated two-file MIR type-fallback patch was reviewed and discarded:
declared struct-text fields already have MIR and HIR type propagation in the
normal field paths, so adding another comparison fallback was not proved to
change this sort. A small native reproducer built through LLVM object code,
but its first link lacked `SIMPLE_PROJECT_ROOT`; a later link timed out while
compiling the hosted runtime. The guest has LLVM 18 `llc` and no default
`llc` or LLVM 23 `llc`, so the diagnostic explicitly selected LLVM 18.
No native comparison result was obtained. The next fix must first reproduce
the array-of-struct field read and sort in one native executable, then inspect
the emitted comparison path before changing MIR or SCV publication.

**Revalidated 2026-11-02: still plausible because OPEN. These are the two blockers left on the FreeBSD QEMU self-host lane after the lane fixes in PR 1141; no merged fix commit with a passing regression is cited in this doc.**

## Resolution (2026-11-03)

2026-11-03: marked fix-implemented-verification-pending. Section 1 reproduces only on a FreeBSD Stage 2 -> Stage 3 cold-init; needs a stage3-capable binary to remeasure. Not re-verified here.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lane boot14: OPEN — section 2 (stage-2 struct-push SEGV) remains the live leg; needs the sanctioned stage-2 build path to fix and verify. No in-lane change.

## Update 2026-11-29

Re-checked on Linux aarch64 (`work/p3-app-remainder-20261129`):
- Section 2 (stage-2 struct-push SEGV) remains FIXED per PR #1144.
- Section 1 (SCV inventory canonicalization): `compile_source_inventory_sort_v1` in `src/lib/scv/compile_source_inventory_core.spl` uses the stable bottom-up merge sort (`O(n log n)`); `compile_source_inventory_identity_cmp_v1` (`2e728cd61d7`) uses `left < right` relying on MIR lowering routing `str` ordering through `rt_text_cmp_any` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:7828-7847`).
- SCV unit specs pass under `SIMPLE_LIB=src bin/simple test ... --mode=interpreter`:
  - `test/01_unit/lib/scv/compile_source_inventory_cold_spec.spl`: 9/9 PASS
  - `test/01_unit/lib/scv/compile_source_inventory_verified_digest_spec.spl`: 3/3 PASS
  - `test/01_unit/lib/scv/compile_source_inventory_startup_perf_spec.spl`: 6/6 PASS
  - `test/01_unit/lib/scv/compile_source_inventory_spec.spl`: 22/22 PASS
- End-to-end FreeBSD Stage-2 -> Stage-3 cold-init remeasure (`SIMPLE_SCV_INVENTORY_COLD_INIT=1`) remains blocked without a Stage-3-capable FreeBSD binary; status stays `fix-implemented-verification-pending`.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/lib/scv/compile_source_inventory_cold_spec.spl`: 9/9 PASS (`--mode=interpreter`).
- `test/01_unit/lib/scv/compile_source_inventory_verified_digest_spec.spl`: 3/3 PASS (`--mode=interpreter`).
- `test/01_unit/lib/scv/compile_source_inventory_startup_perf_spec.spl`: 7/7 PASS (`--mode=interpreter`).
- `test/01_unit/lib/scv/compile_source_inventory_spec.spl`: 22/22 PASS (`--mode=interpreter`).
- Pending: FreeBSD Stage-2 -> Stage-3 `SIMPLE_SCV_INVENTORY_COLD_INIT=1` cold-init remeasure and canonical readback.
