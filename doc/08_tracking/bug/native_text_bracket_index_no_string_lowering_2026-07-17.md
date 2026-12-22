# Native path: `text[i]` bracket indexing has no string-aware lowering — garbage output, then SIGSEGV on comparison
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-07-17
**Severity:** Critical (silent wrong output escalating to crash; core string-indexing feature)
**Status:** closed.
**Task:** #178 native text interpolation + string ops verification round 2 (lane S47)

## Symptom

`s.char_at(i)` (method call) works correctly natively and matches the oracle.
`s[i]` (bracket-index syntax on the same receiver, same semantics per the
codepoint-indexing rule from bug #39: `len()` is bytes, `text[i]` is
codepoint) does **not** — it silently returns a garbage 64-bit integer when
printed, and **crashes with SIGSEGV** when the result is used in an equality
comparison.

## Root cause (found via code read, `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` `case Index(base, index):`, ~line 1622)

The `Index` HIR-expr lowering handles exactly three receiver shapes:

1. `Range` index (`a[1:3]`) — explicitly rejected with a loud build error
   (existing, unrelated fix).
2. Runtime **dict** receiver — routes to `rt_dict_get`.
3. Runtime **array** receiver (`local_is_runtime_array`) — routes to
   `rt_array_get`.
4. **Everything else** (the `else` branch, line 1736-1745) — falls through to
   a raw `emit_gep` + `emit_load`, treating the base local as a flat pointer
   to `result_type`-sized elements and loading at the raw `index` offset.

There is **no case for a `text`/string receiver**. A string in this runtime is
represented as a tagged heap-string handle (see the many `ensure_tagged_str`
/ `rt_string_new` / `rt_interp_cstr` references throughout
`method_calls_literals.spl`), not a raw pointer to codepoint-sized elements.
`s[i]` therefore falls into branch 4: it GEPs into the *tagged handle value
itself* as if it were a flat i64 array and loads 8 bytes from the wrong
address, producing a meaningless 64-bit integer. `.char_at()`, by contrast,
has its own dedicated handling (`method_calls_literals.spl` ~line 1634) that
correctly resolves to a real runtime string-character accessor — this is why
`char_at()` works but `[]` does not.

## Repro 1 — wrong value, no error, in interpolation

```simple
fn main():
    val s = "café"
    print "L2:{s[0]}|END"
    print "L3:{s[3]}|END"
```

- Oracle: `L2:c|END` ... `L3:é|END`
- Native: `L2:729127739747|ENDL3:1808504898734497695|END` (garbage, varies run to
  run/build to build)

`s.char_at(1)` in the same file correctly prints `e` on both paths (control,
proving the receiver/string itself is fine).

## Repro 2 — SIGSEGV on comparison

```simple
fn main():
    val s = "hello"
    val c = s[1]
    if c == "e":
        print "MATCH|END"
    else:
        print "NOMATCH|END"
```

Native run:
```
[simple-runtime] Fatal: SIGSEGV at address (nil)
```
(Oracle prints `MATCH|END`.)

Isolated further: `print(c)` alone (no comparison) does **not** crash — it
just prints the garbage integer (e.g. `4755865198328300622`), confirming the
crash is triggered specifically when the mistyped result is fed into a
string-equality comparison that dereferences it as if it were a real tagged
string pointer.

## Expected

`s[i]` must use string-aware, bounds-checked lowering and return a proper
single-character string, not fall through to the generic raw-array GEP/load
path used for untyped/unresolved receivers. Whether the index unit is a UTF-8
byte or codepoint remains the separate unresolved language decision recorded
in `text_len_bytes_vs_index_codepoints_2026-07-02.md`.

## Suggested direction

Add a string-receiver branch to the `Index` case in `expr_dispatch.spl`,
parallel to the existing dict/array branches: detect a string receiver (via
`self.local_is_str(base_local)` — already used elsewhere in this file, e.g.
the `.len()` field-access special-case at line 427) and route to the same
runtime call `char_at()` uses (`method_calls_literals.spl` ~line 1634), rather
than reaching the raw-pointer `emit_gep`/`emit_load` fallback.

## Verification

- `text_bracket_index` is a strict LLVM/Cranelift parity case covering an
  ASCII raw literal and tagged concatenation receiver, equality,
  interpolation, and one-byte result length. It is selected on macOS,
  Windows, and FreeBSD as well as the full Linux gate.
- UTF-8/codepoint indexing remains a separate semantic blocker: the runtime
  accessor and bounds contract are byte-indexed today, so this fix does not
  claim or silently choose codepoint semantics.
- Source/static gates may pass without executing Simple; native dual-backend
  execution is required before marking this bug closed.

- Reproduced on worktree `/home/ormastes/dev/wt_r_find_infer` at tip
  `ffc0c360ba4` (fetched 2026-07-17), using
  `env -u SIMPLE_BOOTSTRAP bin/simple run` (oracle) and
  `env -u SIMPLE_BOOTSTRAP -u SIMPLE_RUNTIME_PATH bin/simple native-build`
  (native).
- `.char_at()` on the identical receiver/index is confirmed correct on both
  paths in the same probe file, isolating the defect to bracket-index syntax
  specifically.


## Addendum 2026-11-11 — lane compiler5 (P3 batch-5 triage): source fix CONFIRMED; closure BLOCKED on native dual-backend execution (status stays OPEN)

- **Source fix confirmed in current tree:** the `Index` lowering now has the
  string-receiver branch this doc's "Suggested direction" asked for
  (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl:3285-3315`): text
  bases are normalized via `ensure_tagged_str`, bounds-checked against
  `rt_string_len`, looked up via `rt_string_char_at`, and decoded as `str` — no
  raw GEP/load fallback for string receivers. Landed via merge `9e7e7a526edb`
  (PR #7597, 2026-11-07); ADR-005 follow-up `db56bd08e197` (2026-11-09) moved
  the len/char_count basis to code points on the native lane.
- **Interpreter oracle verified on the fresh seed** (build-commit
  46fe8f6b6def, `--mode=interpreter --no-cache`): this doc's strict parity
  fixture shape (raw `"hello"[1]`, tagged `"wo"+"rld"` receiver, parameter-passed
  receiver, equality, one-byte length) prints exactly the gate's expected
  output `truetruetruetrueraw=e/1;tagged=l/1;param=oo`.
- **Per this doc's own closure criterion** ("native dual-backend execution is
  required before marking this bug closed"), the row stays OPEN — **BLOCKED**
  on this Windows host: the `text_bracket_index` strict case builds with
  `native-build` on both LLVM and Cranelift, and the Windows native-build hang
  (build log completes, no binary, process never exits) was confirmed in this
  worktree with a trivial hello-world probe and not retried per lane rules.
- **Exact grant command for a host with a working native-build:**
  `NATIVE_PARITY_CASES=text_bracket_index sh scripts/check/check-native-seed-parity.shs`
  (case at scripts/check/check-native-seed-parity.shs:2258, strict dual-backend,
  exact-output compared).

## Verification 2026-12-22 (wave3-lane6, `rc-1.0.0-rc.78` `linux-aarch64`)

- **Status:** closed (fixed).
- **Evidence:** [vp_close_wave3_lane6_2026-12-22.md](../evidence/vp_close_wave3_lane6_2026-12-22.md)
- Completes dual-backend acceptance alongside the 2026-12-18 `plan15-lane-b` LLVM Stage-3 PASS (previously held solely because Cranelift was unavailable in `simple-p3`).
- `rc.78` Cranelift ARM64 ELF (`compile --format=native --backend=cranelift`) Repro 1 (`"café"[0]`, `"café"[3]`) + Repro 2 (`"hello"[1] == "e"`) + tagged concat (`("wo" + "rld")[2]`): `COMPILE_RC=0`, `REPROS_RC=0`, stdout `L2:c|END`, `L3:é|END`, `MATCH|END`, `raw=e/1;tagged=r/1;eq=true`.
- Seed interpreter specs (seed SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`): `test/01_unit/compiler/mir/text_bracket_slice_codepoint_lowering_spec.spl` 11/11 PASS, `test/01_unit/bugs/text_bracket_slice_char_index_spec.spl` 16/16 PASS.
