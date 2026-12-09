# LLVM native: `Array.get` with an untyped index reads a tagged word as a raw index

Status: FIXED 2026-12-09 on branch `work/cranelift-inline-get-20261209`, P1
(db row `BUG-LLVM-ARRAY-GET-UNTYPED-INDEX-TAGGED-INTO-RT-AT-20261209`).
Found 2026-12-09 while fixing
`cranelift_inline_text_len_array_get_raw_index_2026-12-09.md`.

## Repro

```simple
fn g(xs: [text], k) -> text:
    xs.get(k) ?? "<none>"

fn h(xs: [text], ks) -> text:
    var acc = ""
    for k in ks:
        acc = acc + (xs.get(k) ?? "<none>") + ","
    acc

fn main():
    val ts: [text] = ["e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"]
    print "untyped_param8={g(ts, 8)}"
    print "untyped_param3={g(ts, 3)}"
    val ks: [i64] = [8, 1, 3]
    print "erased_for={h(ts, ks)}"
    val f = \k: ts.get(k) ?? "<none>"
    print "lambda8={f(8)}"
```

| lane | untyped_param8 | untyped_param3 | erased_for | lambda8 |
|---|---|---|---|---|
| interpreter, Cranelift JIT, Cranelift native | e8 | e3 | e8,e1,e3, | e8 |
| LLVM native + C bundle (tip `f49dc387f90`) | `<none>` | `<none>` | `<none>,e8,<none>,` | `<none>` |

Measured on aarch64 Linux. Index 1 reading e8 is a silent wrong element, not
just a miss.

## Diagnosis (confirmed by measurement)

#15669 routes every statically-Array `get` on LLVM to the raw-index `rt_at`
(`llvm_get_owner_is_array`). An index whose static type is erased holds a
TAGGED RuntimeValue: an untyped parameter, a lambda parameter, or an element
of an untyped collection. So `rt_at` reads tagged 8 as 64 (None) and
tagged 1 as 8 (e8).

#15669 caused it. A seed built from its parent `7236c39c0b6`
(`cargo build --release --bin simple --features llvm`) answers these rows
right on LLVM native, because it sent them to `rt_get` with the tagged
index: `untyped8=e8 untyped3=e3 untyped1=e1`, `erased_for=e8,e1,e3,<none>,`,
`lambda8=e8`. That parent seed is wrong on the shapes #15669 fixed: `idxs[0]`
gives e1, `ts.len() - 1` gives None, and `t.len() - 2` gives e1. Each seed
had half the rows right.

## Fix: decided in MIR lowering

A first, backend-only attempt gated `rt_at` on LLVM's vreg type map, plus a
growing list of int type facts. Review rejected it, because the map is
lossy. On fully typed code, `ts.get(c.at())` (user method),
`xs.get(c.at() - 7)`, a trait method, a call inside a generic fn,
`s.index_of("8") ?? 0`, `lib_eight()` from another module and an imported
struct method all regressed on LLVM from 0 wrong at the tip to 6 wrong.
The same class (`ts.get(c.at())`) was already wrong on JIT and Cranelift at
the tip.

The decision now uses HIR types in `mir/lower/lowering_expr_method.rs`:

| receiver / method | operand HIR type | MIR emitted |
|---|---|---|
| array `get` | int (incl. int aliases) | `Call rt_at(xs, i)`, raw index |
| array `get` | anything else (untyped/lambda parameter: already tagged) | `Call rt_get(xs, k)`, as-is |
| array `contains` | int / u64 | `Call rt_contains(xs, boxed)` |
| array `contains` | other | generic path, unchanged (the float-needle contract differs per backend) |
| erased (`ANY`) `get`, after trait/owner dispatch found no user `get` | int / u64 / bool | `Call rt_get(d, boxed)` |
| erased `get` (same) | float / untyped | `Call rt_get(d, k)`, as-is (dict float keys are stored raw) |

Boxing goes through `box_runtime_key_by_hir_type`, which the typed-dict
`get` also uses, so dict behaviour is unchanged.

The erased case sits in the dynamic-dispatch fallback, not before it. An
earlier draft decided it up front and broke a trait-bounded generic, a
trait-typed parameter and an untyped receiver whose trait declares `get`
(41 became 3). Those all lower to `ANY` and need trait dispatch.

Integer `n.max(k)` / `n.min(k)` / `n.clamp(..)` decode an untyped argument
to the receiver's int type first (`coerce_args_for_param_slots`).
`3.max(k)` with k = 8 returned 64.

Every backend change from the first attempt is reverted. `codegen/**` is
byte-identical to release `ce2d6525921`, so the backends map the MIR calls
as-is and no backend type-fact list is involved.

## Evidence (aarch64 Linux, rebased on release/1.0.0 `ce2d6525921`)

The table shows wrong rows against the interpreter on JIT / Cranelift
native / LLVM native. The tip column uses a seed built from release
`f49dc387f90`; the fix column uses a seed built from this branch.

| matrix | rows | tip `f49dc387f90` | fix |
|---|---|---|---|
| P1 + untyped/lambda/for/element/`len-1` (`m2`) | 76 | 18 / 18 / 4 | 0 / 0 / 0 |
| erased receiver | 4 | 4 / 3 / 3 | 0 / 0 / 0 |
| review typed-only `pd` | 20 | 11 / 11 / 0 | 0 / 0 / 0 |
| review cross-module `pf` | 11 | 4 / 4 / 3 | 0 / 0 / 0 |
| review untyped `pc` | 48 | 14 / 14 / 14 | 3 / 3 / 4 |
| index sources `src3` | 16 | 2 / 2 / 2 | 0 / 0 / 2 |
| mixed consumers | 18 | 5 / 5 / 1 | 0 / 0 / 0 |
| `contains` (print, `if`, `not`, method, untyped, u8, u64, text, lambda) | 9 | 4 / 4 / 4 | 0 / 0 / 0 |
| trait `get` (bounded generic, trait param, untyped, direct) | 4 | 0 / 0 / 0 | 0 / 0 / 0 |
| user class `get` through an untyped param (`ug`) | 2 | 1 / 2 / 2 | 1 / 2 / 2 |
| spec probe | 1 | FAIL / FAIL / FAIL | PASS |

Every `get` and `contains` row now equals the interpreter on all four lanes.
The remaining rows were already wrong at the tip, each in the same way, and
are filed:

- `pc` `u_addassign`: `i += k` with an untyped `k`, all compiled lanes
  (`compiled_compound_add_assign_untyped_rhs_tagged_2026-12-09.md`).
- `pc` `u8` / `u8elem`: the INTERPRETER answers None for a `u8` index, and
  the compiled lanes answer e8 (`interp_array_get_u8_index_none_2026-12-09.md`).
- `src3` `s.to_int` / `s.cast` and `pc` `round`: LLVM `f64.to_int()`
  returns the IEEE bits (`llvm_f64_to_int_returns_ieee_bits_2026-12-09.md`).
- `ug`: a user class with its own `get` but no trait, reached through an
  untyped parameter, gets `rt_get`. The JIT prints nil and the native lanes
  reject the handle. This was the same at the tip and is not filed
  separately.

The MIR tests in `mir/lower/tests/get_index_decided_in_mir.rs` are red on
release `ce2d6525921` (3 of 3 failing) and green after:

- `array_and_erased_get_are_decided_from_the_index_hir_type`: 9 rows. At
  the base all 9 are a backend-decided `Array.get` / `get`.
- `array_contains_int_needle_is_boxed_in_mir`.
- `int_max_min_decode_an_untyped_argument`.

`cargo test --release -p simple-compiler --lib` was compared against the
same release base, `ce2d6525921`:

- **Without `llvm`:** 10 failures on both, and the same 10. The base also
  fails the new MIR tests.
- **With `--features llvm`:** both runs abort with SIGILL in
  `codegen::llvm::functions::tests::method_call_static_round_matches_interpreter_half_ties`,
  on the base as well. With that test skipped, head has 30 failures and base
  has 31. The base additionally fails the MIR tests. Head additionally fails
  `sffi_string::tests::string_eq_does_not_leak_a_runtime_string_per_call`.
  That test measures process RSS. It fails 3 of 3 times in a parallel
  `-- interpreter::` run on head and 3 of 3 on base, and passes alone, so it
  is a pre-existing parallel-RSS flake.
- **Also green:** the source-level JIT test
  `tests/seed_jit_inline_text_len_array_get_index.rs`, the spec probe, both
  bug specs, and the release #1104 specs.

## Reproducer carriers

The engine-probe spec cannot drive an LLVM native build. The reproducers are
the MIR tests above and the native matrices run with `--backend llvm`. The
close-evidence specs pin the same shapes on the interpreter and JIT:

- `cranelift_inline_text_len_array_get_spec.spl`: untyped, lambda, `for` and
  `contains` rows.
- `seed_llvm_array_get_tagged_index_spec.spl`: the #15669 element-type and
  index-shape rows.

The release #1104 specs `array_get_option_elements_prevention_spec.spl` and
`result_ok_u64_unannotated_local_spec.spl` pass on the fix seed.
