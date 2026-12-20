# An `i64` stored in an array is TRUNCATED under the JIT (data loss, not a print defect)

- **Filed:** 2026-08-17
- **Status:** CLOSED (P1) — verified on Linux ARM64 strict JIT witness and both unchanged parity SSpecs (root LLVM AOT record `runtime_from_int_still_truncates_61bit_2026-08-17` kept separate).
- **Severity:** High — silent wrong-answer arithmetic. The value itself is
  corrupted in storage; every later read, comparison and arithmetic operation on
  it is wrong. This is not a formatting problem.
- **Component:** Rust seed, cranelift/JIT path (`bin/simple run`, and every
  non-`interpreter` value of `SIMPLE_EXECUTION_MODE`). The tree-walk interpreter
  is correct.
- **Found by:** the i64-interpolation fix in
  `stage3_numeric_interpolation_slot_corruption_2026-08-13.md`. It was the ONE
  line the parity probe still diverged on after that fix landed, which is how it
  was distinguished from the rendering defect it had been hiding behind.

## Repro

```
fn main():
    var arr: [i64] = [9223372036854775807]
    val e: i64 = arr[0]
    print(e)
    print(e == 9223372036854775807)
    print(e + 0)
main()
```

Binary: an isolated build of current HEAD plus the interpolation fix
(`/mnt/data/cargo-i64interp-e29ebf0f/release/simple`; `bin/simple` was not
rebuilt or redeployed). The same divergence is present on the deployed stale
seed.

| expression | `SIMPLE_EXECUTION_MODE=interpreter` | `SIMPLE_EXECUTION_MODE=jit` |
|---|---|---|
| `print(e)` | `9223372036854775807` | **`-1`** |
| `print(e == 9223372036854775807)` | `true` | **`false`** |
| `print(e + 0)` | `9223372036854775807` | **`-1`** |

## Why this is a DIFFERENT root cause from the interpolation defect

The sibling row's defect was in the scalar **renderers**: the value was intact
and only its text was wrong, and `print(x)` on a bare `i64` local was already
correct even before the fix. Here:

- the corruption survives a comparison (`==` is false), so it is not in any
  to-string path;
- the corruption survives arithmetic (`e + 0` is `-1`), so the stored bit
  pattern itself is wrong;
- an explicit `val e: i64 = arr[0]` annotation does not help, so it is not a
  type-inference miss at the read site.

Conclusion: the truncation happens when the value is **stored into or read back
out of the array**, before any consumer sees it. The `-1` / `0` signature is the
familiar `(value << 3) | TAG_INT` 61-bit payload loss (see
`stress_f02_i64_boxing_truncation_2026-07-17.md`), so the array element is being
held as a tagged `RuntimeValue` rather than a raw `i64` — but unlike the
renderer sites, here there is no bypass to add, because the loss happens in the
representation and not in a call. Fixing it means an `[i64]` array must store
raw 64-bit elements (or the box must be lossless), which is a representation
change, not a one-line routing change.

## Not yet isolated

The exact store/load site was not located. Start from the array-literal
construction and `lower_index_expr` in
`src/compiler_rust/compiler/src/mir/lower/`, and from `Value::Array` /
`RuntimeValue` array element handling in
`src/compiler_rust/runtime/src/value/`. Note the sibling comment already in
`lowering_expr_ops.rs` about ANY-typed element reads carrying "the raw tag-boxed
RuntimeValue bit pattern (`v << 3` for small ints)" — that is very likely the
same machinery, seen from the read side.

## Executable pins (deliberately RED)

Both are RED on exactly this defect and on nothing else; per
`.claude/rules/testing.md` a correct spec that fails is a legitimate artifact
and these assertions must not be weakened to make them green.

- `test/03_system/compiler/i64_interpolation_engine_parity_spec.spl` — the
  `agrees with the interpreter on a function-return i64 and an array element`
  example. `Results: 7 total, 6 passed, 1 failed`.
- `test/03_system/compiler/scalar_interpolation_engine_parity_sweep_spec.spl` —
  the byte-identical-lines and no-bare-`-1`/`0` examples.
  `Results: 4 total, 2 passed, 2 failed`.
- Fixture:
  `test/fixtures/repro/compiler/scalar_interpolation/scalar_interp_engine_parity_probe.spl`,
  line `I64_MAX_ARRELEM`.

Note both specs spawn subprocesses: `bin/simple test` is the tree-walk
interpreter and cannot reach the JIT at all, so an in-body assertion here would
be vacuous. They accept `SIMPLE_PARITY_BIN` to point at a binary other than the
deployed `bin/simple`.

## Unblock condition

An `[i64]` array element must round-trip a full 64-bit signed value under the
JIT: `arr[0] == i64::MAX` must be `true` and `arr[0] + 0` must equal `i64::MAX`.
When that holds, the two specs above go fully green with no edit.

## Re-verified STILL OPEN + root cause now localised to one function (2026-08-17)

Binary identity:

```
$ readlink -f bin/simple && stat -c '%s %y' "$(readlink -f bin/simple)"
/mnt/data/worktrees/simple-main/bin/release/x86_64-unknown-linux-gnu/simple
59537240 2026-08-17 12:58:51.339525019 +0000     (the Rust seed, rebuilt 12:58)
```

Repro re-run verbatim on that binary (the record's own program):

```
$ SIMPLE_EXECUTION_MODE=jit bin/simple run r1.spl
-1
false
-1
$ SIMPLE_EXECUTION_MODE=interpreter bin/simple run r1.spl
9223372036854775807
true
9223372036854775807
```

**This is a RUST SEED defect and it is NOT in the array code at all.** It is one
function:

- `src/compiler_rust/runtime/src/value/core.rs:240-244` —
  `RuntimeValue::from_int(i) = Self((i as u64) << 3)`, unconditional shift, no
  overflow check, no heap fallback. `as_int` (`core.rs:283-286`) recovers
  `(bits as i64) >> 3`, a 61-bit two's-complement field, so `i64::MAX` comes
  back as `-1`.
- The capacity predicate `RuntimeValue::fits_inline_int` (`core.rs:270`) already
  exists and is *documented as the specification of the inline channel*, and its
  own doc comment (`core.rs:259-266`) states plainly that `from_int` **does not
  consult it**, and that `HeapInt` / `HeapObjectType::Int` / `as_heap_i64` are
  **readers with no producer**.

So the fix is: make `from_int` heap-box when `!fits_inline_int(i)`, i.e. supply
the missing producer. That is a Rust-seed representation change, deliberately
NOT guessed at here. It is already tracked as its own row —
`doc/08_tracking/bug/runtime_from_int_still_truncates_61bit_2026-08-17.md` — with
RED tests at `src/compiler_rust/runtime/tests/boxed_int_wide_roundtrip.rs`.

Correction to this record's own analysis: the `[i64]` array is not special. Any
value crossing the tagged-`RuntimeValue` boundary above 2^60 truncates; the array
literal is merely one such crossing. Nothing needs changing in the array path.

## 2026-12-12 exact numerical and original parity-fixture seed diagnostics

Isolated release source pin `b6a72529fbe9148cc5259fdaab4326e31bc22a65`.
Windows x86-64 seed `Simple Language v1.0.0-rc.1`, build commit
`1343b77bbaa783bb426683cbf50eb8654bed251d`, SHA-256
`a2e9dd36d0e0f6c2e452fe645c52da140c3f0ee0725ab19227cf80a027bca39a`.
Used `SIMPLE_EXECUTION_MODE=interpreter` and `jit` in separate invocations of
`run`, with `SIMPLE_JIT_STRICT=1` and `SIMPLE_JIT_STRICT_ALL=1`. The latter
flag is present in the seed's own build-commit driver source. No engine
demotion/error was reported; JIT stderr contained only the seed notice.
These are explicit Rust-seed diagnostics, not a self-hosted qualification.

| Original check | Interpreter | Strict JIT |
|---|---|---|
| `print(e)` | 9223372036854775807 | 9223372036854775807 |
| `print(e == 9223372036854775807)` | true | true |
| `print(e + 0)` | 9223372036854775807 | 9223372036854775807 |
| Exact original parity fixture `I64_MAX_ARRELEM` | 9223372036854775807 | 9223372036854775807 |
| Both process exit statuses | 0 | 0 |

The original report's complete three-line program outputs are byte-identical.
The unchanged `test/fixtures/repro/compiler/scalar_interpolation/scalar_interp_engine_parity_probe.spl`
produced 19 byte-identical stdout lines in both modes, not just the array row.
Local logs/probe are under `build/rel100-i64-seed-triage/` in the isolated
checkout. Both `r1-*.stdout` SHA-256:
`eb15b05c29977be1cbf89c445f95e5153f1e814686a699c5d174cfbc4c505973`.
Both `parity-*.stdout` SHA-256:
`a03fe3131f46e2cdaf3570f7b4cbe81e3e9764527ffda7c26f7b79407f8f507e`.

The current release source delegates `RuntimeValue::from_int` to the
range-checked scoped constructor; the linked root record
`runtime_from_int_still_truncates_61bit_2026-08-17` already has a separate
`verification_pending` state for its LLVM AOT and wider acceptance.
Do not count this as a second independent implementation fix, or absorb
that record's remaining obligation into the array-specific verification.

The two original system SSpecs were not executed. A previous attempt to use
this same seed's test harness (TODO #1151, PR #16212) stopped before examples
on unsupported `@representation_boundary`; there is still no admitted
self-hosted Windows runner here. Do not repeat that unchanged harness failure
or count the raw fixture as 7/7 and 4/4 spec verdicts.
Route this unclaimed P1 row to `verification_pending`: execute both named
original specs unchanged on a compatible admitted runner, using
`SIMPLE_PARITY_BIN` with verified intended producer identity and an engine
witness. Preserve both spec receipts. If either fails, return to fixing.
Astra reviewed the scope and status; no code changes or terminal closure.

## 2026-12-17 Verification Update (CLOSED, Linux ARM64)

Verified on `linux_aarch64` (`1b2a8358d5b1af9cfb5c8f779d744de83a12e4c7`) with `SIMPLE_PARITY_BIN=/dev/shm/plan15-p3p4/bin/simple-seed-tip`:
- `test/03_system/compiler/i64_interpolation_engine_parity_spec.spl`: `7 total, 7 passed, 0 failed` (`outcome=OK`).
- `test/03_system/compiler/scalar_interpolation_engine_parity_sweep_spec.spl`: `4 total, 4 passed, 0 failed` (`outcome=OK`).
- Direct parity probe `test/fixtures/repro/compiler/scalar_interpolation/scalar_interp_engine_parity_probe.spl`: 19 lines identical (`I64_MAX_ARRELEM=9223372036854775807`, `exit=0`) across `--mode=interpreter`, strict `--mode=jit` (`SIMPLE_JIT_STRICT=1 SIMPLE_JIT_STRICT_ALL=1`), Stage-2 native ARM64 LLVM ELF (`df6f6bc863e456a246359d631aac0c511722b037249b21e97abdacd9aff13d85`), and Stage-2 native ARM64 Cranelift ELF (`02eb9f36a6cb8ece69aef22cce856ddd8f6ce36e958fb28dd80f775ecff1b813`).
- Root LLVM AOT record `runtime_from_int_still_truncates_61bit_2026-08-17` remains separate.
