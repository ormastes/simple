# u64 `/ % < <= > >=` are signed on the HIR interpreter

**Status:** VERIFICATION_PENDING (P1). HIR interpreter compound `/=` `%=` fixed and parity verified with native LLVM + rebuilt seed JIT (25 Dec 2026); awaiting admitted Stage 2 `run` + Cranelift + LLVM check.
**Date:** 2026-12-23

The self-hosted HIR interpreter divides and orders two integers as `i64`, whatever their type. A `u64` of 2^63 or more is a negative number to it. The program is `test/fixtures/repro/rel100_value_gaps/u64_divide_order.spl`, with `wide = 16000000000000000000`.

| expression | right | rc.78 `run` |
|---|---|---|
| `wide / 4294967296` | 3725290298 | -569676997 |
| `wide % 1000000007` | 784 | -582343224 |
| `wide / 3` | 5333333333333333333 | -815581357903183872 |
| `18446744073709551615 / 2` | 9223372036854775807 | 0 |
| `wide < five`, `<=`, `>`, `>=` | false false true true | true true false false |

Native code is right for two `u64` operands: rc.78 `compile --backend=cranelift` and `native-build --backend llvm`, and both Rust seed lanes, print the right column.

A signed value against a `u64` (`fn below(a: i64, b: u64): a < b`) is the limit listed in the narrow-wrap record, and has a second cause in native code: both operands were compared unsigned, so `below(-1, 5)` is false on rc.78 Cranelift, rc.78 LLVM and the seed JIT. The seed interpreter gives true.

## Cause

- `eval_binop_values` asked for the operand's signedness only for `>>` and for an int beside a non-int. Int/int `Div`, `Mod` and the four orderings used the `i64` operators.
- A bare name carries no type in HIR, so the interpreter could not tell a `u64` local from an `i64` one.
- MIR lowering picked the unsigned compare when either side was `u64`.

## Fix

- HIR lowering (`expression_core.spl`, `int_typed_operand_v1`): the operands of `/ % < <= > >=` (and of the other arithmetic with a `u64` side) carry the integer type of their binding when one side is `u64`.
- Interpreter (`interpreter_binop.spl`, `interpreter_expr.spl`): with an unsigned operand, `/` and `%` are unsigned (`interp_u64_div`) and the orderings go by value (`interp_mixed_order`): a negative signed operand is below every unsigned one.
- MIR lowering (`expr_dispatch.spl`): a signed operand ordered against a `u64` is "signed side negative" joined with the unsigned compare. A plain literal beside a `u64` is a `u64` and keeps the single unsigned compare, also when it is 2^63 or more (`a < 18446744073709551615`).

A literal of 2^63 or more beside a `u64` was a negative `i64` on the interpreter: `fn lt_max(a: u64): a < 18446744073709551615` gives false for 5 on rc.78 `run` and on the seed interpreter. HIR lowering now types every unsuffixed literal beside a `u64` as `u64` (`hir_is_plain_int_literal`); before, only a literal with a non-negative word was.

## Review follow-up (2026-12-23)

- **Speed.** The first version asked for the signedness of both operands of every integer `/ % < <= > >=`. Now the interpreter tests `has_type_` first, and for a stamped operand the operator class second: HIR lowering stamps an operand only where its type matters, so the unstamped i64 path has one field test for each side. Measured with an i64 loop of 14,000 iterations on the HIR interpreter (three operators and two comparisons each), user CPU seconds, runs alternated, host load 30 to 45:

  | run | seed sha256 | release source | first version | now |
  |---|---|---|---|---|
  | 7 each, at the tip before the merge | 4656de10f253 | median 28.73, min 24.83 | 32.33, 26.74 | 26.41, 23.90 |
  | 7 each, at the merge, private seed copy | 471f3e4839dc | 30.85, 27.24 | 30.92, 29.24 | 31.48, 27.49 |
  | 6 each, `var s: i64` and `var i: i64`, final code | 471f3e4839dc | 32.58, 31.05 | not run | 30.21, 28.86 |

  Runs of one side spread by up to 30%, so these numbers cannot show a 2% bound. By the minimum, the first version is 7 to 8% slower than release source in both runs and the current code is between 7% faster and 1% slower. Rows 1 and 2 measured the `has_type_` gate alone; the operator class test for a stamped operand was added after them and is in row 3. No run mixes two seeds.
- **`==` and `!=`** of a signed value and a `u64` compare by value on both lanes: `-1 == 18446744073709551615u64` is false. Both seed lanes say true. A text scan for a `u64` name compared with a negative literal finds 9 lines in `src`; in all 9 the other side is signed.
- **`/` and `%`** of a signed value and a `u64`: both seed lanes read the signed side as a `u64` (`-10 / 5u64` is 3689348814741910321, `-7 % 5u64` is 4), which is not right by value, and a negative quotient has no `u64` value. HIR lowering refuses it: `E-HIR-MIXED-SIGN-DIV`, asking for a cast. A plain literal beside a `u64` is a `u64` and is not refused. Refused shapes, by probe: an annotated signed local, a local bound to a typed value, a field, a constant, a call result and `xs.len()`. Not refused by HIR lowering (correction 2026-12-23; the first text said an inferred local was refused, which is wrong for a literal initialiser): `val x = -10` then `x / u`, `val x = si() + 1`, `(si() + 1) / u`, a `for` variable, `x /= u`, and a negative literal (`u / -2` was read as a u64). Type inference covers these since 2026-12-23: `[E-TYPE-MIXED-SIGN]` for `/` and `%` and for a negative literal beside a u64, `[W-TYPE-MIXED-SIGN]` for `+ - * & | ^` (`30.types/type_infer/inference_expr.spl`, spec `test/01_unit/compiler/type_infer/mixed_sign_u64_spec.spl`). `simple check` reports the error; a build reports it as a warning until the census of `src`, `test` and `examples` is done. Comparisons and shifts are not affected. Both messages name the cast (`len() as u64`).
- **Census for the new error.** 418 files of `src/compiler`, `src/lib`, `src/app` and `src/os` have a `/` or `%` on a line that names a `u64` thing. Each was parsed and lowered alone by the self-hosted front end with the check on (the seed runs it as source; a control file with `u / n` is reported). One site is refused, `src/os/tools/simplebox/simplebox_fs_applets.spl:627` (`entries.len() / 2u64`), and has a cast now. Limit: a file lowered alone does not know types from other modules, so a site whose `u64` or signed operand type comes from an import is not counted.

## E-TYPE-MIXED-SIGN and its census (2026-12-23, rel100-value-gaps4-c21f)

Type inference (`30.types/type_infer/inference_expr.spl`, `mixed_sign_diagnostic`) looks at the operand types before unification: `[E-TYPE-MIXED-SIGN]` for `/` and `%` between a signed integer and a u64 or usize and for a negated literal beside one, `[W-TYPE-MIXED-SIGN]` for `+ - * & | ^`. Shifts and comparisons of two typed operands are not affected. A plain literal is never the signed side; a literal above the i64 range (`18446744073709551615`, `0xffffffffffffffff`) is a u64 literal. **Both are warnings in a default build for now** (errors only under the deny profiles). `E-HIR-MIXED-SIGN-DIV` stays as a backstop, because inference does not run on every path.

Census, one file at a time through `parse_and_build_module`, HIR lowering and `HmInferContext.infer_module` (imports not resolved, so a type that comes from another module is not seen):

- Filter 1: the file contains the text `u64` or `usize`; `vendor/` excluded: 5,613 `.spl` files in src, examples and test. Files without either text cannot have a site, except through a type of another module.
- Filter 2: outside comments and string literals the file also has a `/` or `%` operator (also `/=`, `%=`) or a negated integer literal beside an operator: 2,841 files. Filter 2 keeps every possible blocking site; it drops files that could only warn, so the warning list below is not complete.
- Checked so far: all 840 filtered files of src/lib, src/app and src/compiler outside the frozen directories, except three that passed the 25 minute limit of one run and are **not checked**: `10.frontend/core/_ParserDecls/enum_module_body.spl`, `50.mir/_MirLoweringExpr/method_calls_literals.spl`, `70.backend/backend/cuda_backend.spl`.
- Blocking sites: 4, all real and repaired: `src/lib/gc_async_mut/allocator.spl:423,425` (`offset % object_size`, `offset / object_size`, i64 beside usize), `src/lib/gc_async_mut/gc.spl:452` and `src/lib/nogc_async_mut/gc.spl:457` (`size / word_size` with an inferred i64 local). HIR lowering found the two gc sites as well and nothing that inference missed.
- False refusals: 4 (`80.driver/scv/db_retention.spl:174,226`, `80.driver/scv/db_bridge.spl:116`, `nogc_async_mut_noalloc/baremetal/riscv/sbi.spl:108`), all a u64-maximum literal read as a negative one by the first form of the rule. The rule is fixed; with it these files and the repaired ones give 0 sites.
- Warning sites found (not repaired): `common/compress/zstd_bits.spl:76`, `common/crypto/argon2.spl:99`, `common/crypto/x25519.spl:220`, `common/ui/theme_notification_protocol.spl:127` (`|`); `nogc_async_mut/allocator.spl:348`, `nogc_sync_mut/allocator.spl:348` (`*`); `nogc_async_mut/http_server/tls13_record_adapter.spl:180`, `nogc_async_mut_noalloc/baremetal/arm64/test_support.spl:136`, `nogc_async_mut_noalloc/baremetal/riscv/plic.spl:70,78` (`+`); all under `src/lib`.
- **Two classes, counted apart.** The E class (`/`, `%`, a negative literal beside a `u64`) gives a wrong value: 4 sites, all repaired, and this is the only class that the later blocking change turns into an error. The W class (`+ - * & | ^`) gives the same 64 bits whichever way the signed side is read, so it stays a warning and its sites are not repaired: the ten lines above, in nine files, are W sites that were found and left on purpose, not missed E sites. The count of ten is a lower bound: filter 2 drops a file that has no `/` or `%`, so a file that can only warn was not read.
- An expression made only of plain literals (`r += 1 + 1`, `r -= 2 * 3`, `r += (if c: 1 else: 2)`) has no sign of its own and is silent, like one literal (review 45); so is a `match` whose arms are all plain literals (review 62). A subtraction of literals is left out, because it can be negative.
- An explicit `simple check` and the deny profile refuse the E class, so `u == -1` and `r += -1` on a `u64` stop there (a default build shows them as a warning line until the blocking change). Sites of the E class in src/compiler, src/lib and src/app outside the frozen directories, in the 843 files that the census read: **0 left** (four `/` and `%` sites, repaired here; no negative literal beside a `u64`: the five hits of that kind were the u64 maximum written as a literal, which the rule now reads as a u64). Files that filter 1 or 2 dropped were not read.
- A compound assignment keeps its option check: `i += o` with `o: i64?` is `E-OPTION-UNGUARDED-ASSIGN` as before. The sign check had returned before it (review 62); it now only stands for the generic mismatch of the two integer types.
- The sign check of a compound assignment synthesizes the value, and the old path does it again: a diagnostic inside the value was reported twice by `simple check` (`i += (if n == nil: 1 else: n)`: two `E-TYPE-NIL-COMPARE`, review 65). What the first pass reported is dropped when it has no sign diagnostic.
- Decision 13 (a plain literal beside an f32) is not in this branch: its two commits are reverted here (de230d19dba) and come back on a branch of their own, together with the store rule for f32 slots.
- Correction (same day): the three files named above as "passed the 25 minute limit" were not slow. The limit was that of a whole chunk of up to 20 files, and the worker marked the file that was running when the chunk ended. Run alone, with both rules: `enum_module_body.spl` (3,130 lines) 70 s, `cuda_backend.spl` (1,858 lines) 74 s, `method_calls_literals.spl` (9,491 lines) 242 s, each with 0 findings. Cut-down copies of `method_calls_literals.spl` show a cost that grows with the file and not faster: 177 lines 4.9 s, 358 lines 11.4 s, 800 lines 26.9 s, 1,601 lines 42.6 s, 3,207 lines 98 s, 7,389 lines 267 s (parse, lower and infer together, 27 to 36 ms a line on the Rust seed interpreting the checker; parsing is two thirds of it). No performance row is needed for the checker.
- Open before the error can block: the frozen directories (761 filtered files; a site there counts when inference finds it and HIR lowering does not) and test and examples (1,182 files); both wait for the native census.

## Not fixed

- The Rust seed interpreter: it compares `-1 == 18446744073709551615u64` as true and reads an unsuffixed u64-maximum literal beside a `u64` as -1 (`five < 18446744073709551615` is false). Both seed lanes accept the mixed `/` and `%`.
- A mixed `/` or `%` whose operand types HIR lowering does not know (a call result without a typed binding) is not refused.

## Seed JIT repair (2026-12-25, rel100-p1-u64-div-order)

- `src/compiler_rust/compiler/src/codegen/instr/core.rs`: a signed operand against an unsigned one orders by value (`neg | ucmp` when the comparison holds for a negative signed side, `!neg & ucmp` otherwise), and `==` / `!=` require the signed side to be non-negative. A literal operand keeps the old unsigned compare, so a literal beside a `u64` still stands for a `u64`. "Literal" is decided on MIR (`literal_int_vregs`: a `ConstInt` dest or a `Copy` of one, computed once per function), not on Cranelift `iconst`, because a local read in the same block returns its defining value: `val a: i64 = -1` then `a < five_u64` takes the mixed path. `Neg` is not followed, so `-1` (and an inlined `a: i64` parameter bound to it) is signed.
- Known limit: a negative value that MIR folds into one `ConstInt` (a hex literal of 2^63 or more passed to an `i64` parameter of an inlined function) is still read as a `u64`; the mixed-sign rule makes that source a warning.
- `src/compiler_rust/compiler/tests/unsigned_semantics_engine_parity.rs`: `signed_against_u64_orders_by_value_on_interpreter_and_jit` (26 rows on both engines: all four orderings with the signed side on either side, i8/i16/i32 signed sides, u8/u32 unsigned sides, a literal-initialised local, a value out of a loop) and `signed_against_u64_equality_by_value_on_jit` (9 rows, JIT only, including i32 -1 against u32 max).
- The reproducer on a rebuilt seed with `SIMPLE_EXECUTION_MODE=jit` prints `mixed: below=true below_big=true above=true under=false`; the released seed printed `below=false below_big=false above=false`.

## Verification

- `test/01_unit/compiler/mir/u64_unsigned_ordering_spec.spl` on the Rust seed running `src/compiler` as source: 1 of 6 pass without the fix, 15 of 15 with it (the narrow signed, large literal, equality, narrow-unsigned-beside-u64, and refusal cases were added later).
- `test/01_unit/compiler/mir/u64_divide_order_parity_repro_spec.spl` (2/2 PASS) and `test/01_unit/compiler/mir/u64_divide_order_parity_prevention_spec.spl` (2/2 PASS): verify HIR interpreter + native LLVM (`native_program_output`) parity across `0`, `1`, `-1`, `i64::MIN`, `i64::MAX`, `2^63`, `16000000000000000000u64`, `u64::MAX`, compound `/=` `%=` on locals/fields/array elements (fixed in `interpreter_calls.spl` + `interpreter_binop.spl` on 2026-12-25), and all 6 mixed-sign comparisons.
- Rebuilt bootstrap seed (`448cdc015a51`) prints the expected lines of `u64_divide_order.spl` in both interpreter and `SIMPLE_EXECUTION_MODE=jit`.
- Pending: run `u64_divide_order.spl` on a rebuilt admitted Stage 2 compiler with `run`, `compile --backend=cranelift`, and `native-build --backend llvm`.
