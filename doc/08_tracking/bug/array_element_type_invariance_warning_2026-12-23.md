# An array of one element type is accepted where another is declared (decision 20)

**Status:** VERIFICATION PENDING. The warning exists (2026-12-23, rel100-array-elem-c21f) and `array_element_invariance_spec.spl` passes 17/17 on bootstrap seed interpreter (`source_sha=267ba128d6ac`, `environment_id=linux_aarch64`); the census on a rebuilt Stage-2/Phase-3 compiler and error promotion remain pending.

## Rule

Decision 20: an array type is invariant in its element type. `[u8]` is packed bytes and `[i64]` is words, so `[u8]` given where `[i64]` is declared shares storage of another layout; rc.78 native code reads 25 for 200 without a diagnostic. The same holds for element types of equal size (`[i32]` into `[u32]`, `[f32]` into `[f64]`). Allowed: an untyped literal (it takes the declared element type), a generic `[T]`, `list`, an alias, a single value that widens (`xs_i64.push(a_u8)`).

## What exists

Type inference already refused these crossings as the generic `E1003` mismatch (`expected i64, found u8`, with no word about arrays), and a default build drops that finding (`check_silently_passes_type_errors_parse_only_2026-09-01`). Now `[W-TYPE-ARRAY-ELEM]` (`30.types/type_infer/inference_expr.spl`, `report_array_elem_crossing`) is reported where a value is checked against a declared type, with the kind of crossing and both types:

| kind | refused program | allowed program |
|---|---|---|
| argument | `take(bs)` with `take(ws: [i64])`, `bs: [u8]` | `take([1, 2])`, `takeb(bs)` |
| return | `fn r(bs: [u8]) -> [i64]: bs`, also with `return` | `return [1, 2]` |
| declaration | `val xs: [i64] = bs`, `val xs: [i64] = mk()` | `val xs: [u8] = [200, 100]`, `= []` |
| assignment | `xs = bs` for `var xs: [i64]` | `xs = [1, 2]` |
| field | `Hold(ws: bs)` | `Hold(ws: [1, 2])` |
| element of an outer array | `val n: [[i64]] = [bs, ws]` | `val n: [[u8]] = [[1, 2], [], bs]` |
| element of a tuple | `val t: ([i64], i64) = (bs, 1)` | `([1, 2], 1)` |
| slice of an array | `take(bs[0:1])`, `val xs: [i64] = bs[1:]` | `takeb(bs[0:1])`, `bs.slice(0, 1)` |
| element (`push`, `insert`, `append`) | `xs.push(opt(1))` for `xs: [i64]`, `opt` returns `i64?` | `xs.push(a_u8)`, `os.push(opt(1))` for `os: [i64?]` |

An index store of an optional (`xs[0] = opt(1)`) is `E-OPTION-UNGUARDED-ASSIGN` already. Silent as wanted: generic `[T]`, alias `[Byte]`, a method on `[u8]`, `[u8]?` unwrapped by `if val`.

The check fires only when both sides resolve to arrays (or slices) of primitive element types (integers, floats, bool, char, text; an optional primitive on the given side). Named element types stay with the generic mismatch. The warning replaces the generic mismatch only for a pair of number types; with bool, char, text or an optional on one side the mismatch is raised as before, because it can be a mandatory error of the build (`E-TYPE-BOOL-TEXT` for `[bool]` beside `[text?]`; the first version swallowed that one, found by `bool_return_optional_text_repro_spec`).

Spec: `test/01_unit/compiler/type_infer/array_element_invariance_spec.spl`, 13 of 13 on the Rust seed running `src/compiler` as source; 1 of 10 without the first change.

## Placement (coordinator, 2026-12-23, amendment of decision 20)

The self-hosted rule lives in type inference alone, with no HIR backstop: inference sees inferred locals and call results, HIR lowering sees declared types only, and inference had the generic refusal already.

## The seed today (run, private seed sha256 471f3e4839dc, `simple run`)

The Rust seed refuses **only a given `[u8]`** (corrected after review 50; the first version of this section said "every kind"). `reject_u8_array_into` in `hir/lower/module_lowering/function.rs` gives `error[E1003] type mismatch: ... is declared as `[i64]` but receives `[u8]`; arrays do not convert element types` at an argument, return value, declared binding, assignment, struct field, element of an outer array, a slice and an inferred local. Every other pair of number types is accepted:

| kind | seed today |
|---|---|
| an inferred local (`val ys = mk()` then `take(ys)`) | refused, as an argument |
| `xs.push(opt(1))` into `[i64]` | accepted; `xs[0]` prints 3255955210049, the Option word |
| tuple element (`val t: ([i64], i64) = (bs, 1)`) | accepted; reads 200 and 8 |
| `[i32]` into `[u32]` | accepted; -1 reads as 4294967295 |
| `[f32]` into `[f64]` | accepted; reads right (0.1f32 as 0.10000000149011612, 2.5) |
| `[i32]` into `[i64]` | accepted; reads right (-1) |
| `[i64]` into `[u64]`, `[u64]` into `[i64]`, `[u32]` into `[i32]` | accepted; the other sign is read (-1 as 18446744073709551615, the maximum as -1) |
| `[f64]` into `[i64]` | accepted; **garbage**: 1.5 reads 4609434218613702656 |
| `[i64]` into `[f64]` | accepted; **garbage**: 3 and 400 read as denormal numbers (0.000...) |
| `[i64]` into `[u8]` | accepted; wraps: 300 reads 44, 65535 reads 255, the length stays |

So the seed lacks the rule for a tuple element, for every pair that does not start from `[u8]`, and for an optional given to `push`. Decided for the next seed (coordinator, 2026-12-23): it refuses what reads wrong, a signed against an unsigned type in any width and both directions, and a float against an integer type; the pairs that read right (`[i32]` into `[i64]`, `[f32]` into `[f64]`) wait until this warning is an error. The optional given to `push`, `append`, `insert` and an index store is part of the seed row `seed_optional_accepted_in_plain_scalar_slot_2026-12-23` (lane A's branch), since a scalar binding has the same fault. Not built: the seed source for both.

## Gaps

- A default build shows the warning since the gate names it beside the mixed-sign warning (`collect_module_fn_value_receipt_v1` and the full pass); it does not fail the build.
- An explicit `simple check` refuses a crossing of two number types, as it did before the rule (it was the generic mismatch `E1003`; the text is the new one). Only the optional given to `push` or `insert`, which no check reported before, is a warning there. A default build shows every kind as a warning.
- Silent on purpose (review 50): a fill literal (`val a: [u8] = [0; 4]`, accepted like `[0, 0, 0, 0]`; since review 65 also a plain float fill for a float array, `val a: [f32] = [0.0; 4]`, while `val a: [u8] = [0.5; 4]` keeps its mismatch), and a slot whose element type is a type parameter (`pair([1, 2], bs)` for `fn pair<T>(a: [T], b: [T])`), because what `T` stands for depends on the order of the arguments. An explicit check still gives the generic mismatch for that order, as before the rule. A generic struct field (`Gen(xs: bs)` for `struct Gen<T>`) takes the same path in the code but is **not probed**: the check harness answers `undefined: Gen` for a generic constructor.
- Silent on purpose (gate pass over the compiler closure, 247 files, 0 errors): plain literals in return position where a number array is declared (`fn f() -> [u8]: [200, 7]`, with `return`, and as the arms of a match). HIR lowering types such a literal by the declared return type, so no array of another type exists: a probe reads the same elements as from a `[u8]` local on both lanes. The three warnings of the pass (`smf_name_bytes`, `external_bom_bytes`) were of this kind. An arm that is not a literal keeps the warning.
- Still wide, found by the narrow-slots session: a container without a declared type (`val s = xs + [n]`), concat and `extend` with a wide array.
- Not covered: an enum payload, a closure signature, a comprehension (`[x for x in bs]` is an unsupported expression in inference).
- A slice of an array is typed now (`xs[a:b]` arrives as `xs.slice(a, b)` and had no type in inference); that also lets the generic mismatch see slices it did not see before.
- No census yet. It runs with a native compiler after the next Phase 3 build (`~/.claude/handover/rel100-bugfix-c21f/bin/typecensus.sh <binary> <file list>`: one line per finding for this rule and the mixed-sign rule; tried with stand-in binaries only).

## Review 74 (2026-12-23)

In return position only bare or negated literals take the declared type (`200 * 2` does not: 400 in the interpreter, 144 natively). Integer literals for a float array are taken only in a direct `return [..]`; in `return if`, `return match`, a text-match tail, a fill and a computed element native code stores raw integer bits, so those stay reported. See `native_int_literals_in_float_array_raw_bits_2026-12-23`.
