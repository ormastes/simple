# site_j_mut_sibling_drops_struct_entry_copy_2026-12-15 — plain struct param aliases the caller beside a `mut` sibling

**Severity:** P1 (silent value-semantics hole, native/self-hosted lane)
**Status:** CLOSED -- re-verified at `c1f6d40415a5f415c2110f9bb93bbaccd9323a7c` on `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`, native) and `SEED_TIP` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`, MIR prevention)
**Found by:** Fable perf/mem audit follow-up, 2026-12-15
**Spec:** `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl` (native-build probe; run with `SIMPLE_BIN=<abs stage2> <stage2> run <spec>`, ~1 min, ~1 GB)
**Introduced:** `09760f3f95f` (2026-12-02, "perf(mir): free returned structs ... (port #13447)")

## Defect

Site J copies a plain (non-`mut`) by-value struct parameter on function entry
so the callee never aliases caller storage. The read-only-leaf elision may drop
the copy only when **no** sibling parameter is `mut`: a `mut` sibling can alias
the same struct (`f(a, a)`) or carry the parameter out (`sink.push(p)`).

`site_j_keeps_struct_entry_copy_v1`
(`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl:1517`) starts:

```
if not is_named_struct or is_class_param or fn_has_mut_param or param.is_mutable:
    return false
```

`fn_has_mut_param` is `fn_.is_mutable or fn_.is_async or any param.is_mutable`
(`function_lowering.spl:1061`). So in every `me` method, async function, or
function with a `mut` parameter, **every** plain struct parameter is bound
directly to the caller's storage, read-only or not.

Before `09760f3f95f` the same condition was
`is_read_only_leaf = ... and not fn_has_mut_param and struct_param_read_only_leaf_v1(...)`:
a mut sibling *disabled the elision* (copy kept). The extraction into the
helper inverted it into "a mut sibling disables the copy".

The seed does the opposite and is correct: `site_j_keeps_entry_copy`
(`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs:2083`) keeps the
copy for every non-`mut` param unless `!any_mut_param && read_only_leaf`.

`rsf_param_keeps_entry_copy_v1` reads the same helper, so the returned-struct
free proof is conservative under the bug (no use-after-free from this), only
the entry copy is lost.

## Repro (native, self-hosted Stage 2)

Binary `~/.claude/handover/sub4-20261213/stage2_relctl_7a44eb2` (release
control, aarch64), `native-build --entry <repro>.spl`, 17-60 s, 0.6-0.85 GB:

```
struct Pt:
    x: i64
    y: i64

fn read_after_sibling_store(p: Pt, mut q: Pt) -> i64:
    q.x = q.x + 100
    p.x

fn stash(p: Pt, mut sink: [Pt]):
    sink.push(p)

fn stash_no_mut(p: Pt) -> [Pt]:
    var out: [Pt] = []
    out.push(p)
    out

# main: stash(c, sink); c.x = 99; print sink[0].x
#       read_after_sibling_store(e, e)
#       kept = stash_no_mut(f); f.x = 99; print kept[0].x
```

Observed:

```
case2 stashed x = 99 (expect 7)                       <- WRONG
case4 aliased p.x after sibling store = 101 (expect 1) <- WRONG
control stashed x = 7 (expect 7)                       <- no mut sibling: correct
```

The control differs from case 2 only by the `mut` sibling, isolating the gate.
A `me` method reading a plain struct param (`acc.absorb(d)`) printed the right
value in this repro (no alias formed), but the param is bound without copy too.

## Exposure

Any `me` method, async fn, or fn with a `mut` param that takes a plain struct
by value and either stores it somewhere that outlives the call or receives an
aliased argument. #17459 (16 class methods `fn` -> `me`) and the unlanded
free-`me` lane widen the set.

## Fix direction (as filed; applied, see "Fix")

Restore the pre-`09760f3f95f` meaning: drop `fn_has_mut_param` from the
early-return line and gate the leaf elision on it instead:

```
if not is_named_struct or is_class_param or param.is_mutable:
    return false
...
if not fn_has_mut_param and struct_param_read_only_leaf_v1(fn_.body, param.symbol.id, self.symbols):
    return false
true
```

This adds an entry copy (and its site-J free) to plain struct params of every
`me`/`mut`/async function, so it needs the per-call alloc/RSS A/B the
three-axis rule requires, and a check that `me` receivers (`is_me_receiver`)
stay uncopied. The returned-struct free proof follows automatically.

## Evidence limits

- The "expect" values come from the documented value semantics
  (`structs_spec.spl`: structs are copied by default) and the seed's
  `site_j_keeps_entry_copy`; no seed native-build of the repro was run.
- Case 2 (`stash`) is the clean evidence: distinct caller variables, the
  only difference from the correct control is the `mut` sibling. Case 4
  passes one struct as both the plain and the `mut` argument, which may
  itself be an exclusivity violation, so it is secondary.
- The MIR spec counts `structcopy_present*` blocks (same probe as
  `struct_param_read_only_leaf_elision_spec.spl`); it was not executed (see
  the header). A `me`-method example (escaping plain struct param pushed into
  a `self` field) is not pinned in the spec yet.

## `me`-method repro (same binary, 52 s, 0.83 GB)

```
class Bag:
    items: [Pt]

impl Bag:
    me keep(p: Pt):
        self.items.push(p)

# main: bag.keep(c); c.x = 99; print bag.items[0].x
```

Observed `me-case stashed x = 99 (expect 7)`: a plain struct param of a `me`
method that escapes into `self` stays aliased to the caller's variable. This
is the exposure #17459 (16 class methods `fn` -> `me`) widens. (Its control is
the free-function `stash_no_mut` above; a `fn` twin of `keep` cannot store
into `self`.)

## Root cause of the inversion

`09760f3f95f` is a returned-struct-free port (#13447) with an empty commit
body. It moved the inline site-J condition into
`site_j_keeps_struct_entry_copy_v1` so the new rsf proofs could share it. The
old inline form bound directly when
`is_me_receiver or is_mut_param or is_class_param or is_short_param or is_read_only_leaf`,
with `is_read_only_leaf` already requiring `not fn_has_mut_param`. The helper
put `fn_has_mut_param` on the early-return line instead, which turns "a mut
sibling disables the elision" into "a mut sibling disables the copy". The
commit, its bug-doc delta (`native_struct_arg_per_call_leak_2026-12-01.md`)
and its spec do not mention or measure `me`/mut functions, and the comment
above `fn_has_mut_param` in `function_lowering.spl` still states the old
meaning, so the inversion reads as unintended. PR #13447 itself was not read.
It did buy speed: the A/B below shows `me`/mut-sibling calls with a plain
struct param running about 0.25 us (~75%) faster without the copy. The fix
gives that back; the copy was the pre-inversion cost and is the seed's cost.

## Fix

`site_j_keeps_struct_entry_copy_v1` early-returns only for non-struct, class
and `mut` params; `me` receiver and strict short params still bind directly;
the read-only-leaf elision now requires `not fn_has_mut_param`. This is the
pre-`09760f3f95f` rule. See "Seed check" below for how it compares with
the seed. `rsf_param_keeps_entry_copy_v1` reads the same helper, so the
returned-struct free proofs see the copy exactly where lowering makes it.

Seed check: the seed builds `HirFunction.params` from `ctx.locals`
(`hir/lower/module_lowering/function.rs:1842`) after adding `self` as a
mutable local in `me` methods, so its `any_mut_param` is true in every `me`
method. The rule above therefore matches the seed for `me` and `mut`
siblings. The only divergence is async: the seed may elide a read-only-leaf
param there, while this rule keeps the copy (todo 1475).

## Verification (Stage 2 pair at base 85021fae3fd)

Both Stage 2 binaries were built from the same base with
`bootstrap-from-scratch.sh --full-bootstrap --stop-after-stage2` (aarch64).
Stage 2 is emitted by the Rust seed (`producer=rust-seed`), so the rule
changes code that Stage 2 compiles, not Stage 2's own code.

| binary | source | sha256 | build wall / max RSS |
|---|---|---|---|
| `stage2_sjctl_85021fa` | release/1.0.0 `85021fae3fd` | `de5f4caa86fb` | 3961 s / 3.99 GB |
| `stage2_sjfix_92366dd` | `85021fae3fd` + fix `92366dd25b1` | `48f721845070` | 5025 s / 3.96 GB |

The build walls are single runs under different box load, so they are not an A/B.

Spec (`SIMPLE_BIN=<bin> <bin> run <spec>`, MemoryMax=6G, nice 19):

| binary | result | wall / max RSS | output |
|---|---|---|---|
| `stage2_relctl_7a44eb2` | red | 60-121 s / 1.04 GB | MUTSIB 99, MEKEEP 99, RET 99, MERET 99 |
| `stage2_sjctl_85021fa` | red | 60-66 s / 0.93 GB | same |
| `stage2_sjfix_92366dd` | green | 66-74 s / 0.93-0.98 GB | all 7; MERECV 5, MUTPARAM 101 (write-through kept) |

`seed_rel16705` prints all 7 for the same fixture (343 s, 2.6 GB). The new
`seed_efa9a1bacafe` cannot build it (bugs `seed_efa9a1b_native_build_*`).

Per-call benches (native-build with each Stage 2; tight loop, `val p = Pt(..)`
then the call; 3 runs, alternating order; mean wall, max RSS identical on
both sides):

| bench (calls) | ctl | fix | RSS ctl / fix |
|---|---|---|---|
| `me add(p)` storing `p.x` into self, 1M / 4M | 0.33 / 1.41 s | 0.59 / 2.41 s | 72.8 / 289 MB both |
| `me add_read(p)` read-only leaf, 1M / 4M | 0.34 / 1.30 s | 0.58 / 2.19 s | 72.8 / 289 MB both |
| `acc_into(p, mut out)`, 1M / 4M | 0.32 / 1.42 s | 0.57 / 1.97 s | 72.8 / 289 MB both |
| `plain_read(p)` no mut sibling, 1M / 4M | 0.20 / 0.80 s | 0.20 / 0.80 s | 1.1 MB both |
| stash + stash_and_return + me keep_and_return, 1M / 4M | 0.30 / 1.37 s, BAD=n | 1.15 / 4.99 s, BAD=0 | 92 / 368 vs 306 / 1223 MB |

- The fix adds one copy plus one exit free per call to `me`/`mut`-sibling
  functions: about +0.25 us per call, with no change in RSS. This is the cost
  before 09760f3f95f and the cost the seed pays.
- Allocation counts were not measured directly. "One copy and one free" is
  inferred from the flat RSS and the lowering.
- The escaping shapes retain about 214 B more per iteration. These are the
  three stored copies the semantics require (`sink`, `sink2`, `bag.items`
  each own one, where the control shares the caller's block), not a leak.
- Returned params are neither double-allocated nor double-freed: correct
  values, no crash at 4M iterations.
- The ~72 B/call growth on the `me`/mut benches is present on the control
  too (the caller's per-iteration struct is never freed): todo 1476.
- Async is unmeasured, because a native async bench fails HIR lowering on
  Stage 2 (`unresolved type: Future`): todo 1475.

Compiler self-hosting proxy (`<stage2> native-build --source src/compiler
--source src/lib --entry-closure --entry src/compiler/10.frontend/treesitter/outline_lexer.spl`,
3 alternating runs; every run exits 1 at link with `undefined symbol: __simple_main`
because the file is not an entry point; the time is the compile):
ctl 546 / 483 / 343 s at 3.67-3.79 GB; fix 496 / 401 / 602 s at 3.67 GB.
No measurable difference; the run-to-run noise is larger than any effect.

Evidence: `~/.claude/handover/sub4-20261213/sj_perf/` (`summary.txt`,
`extra/summary.txt`; bench sources in `bench/`, driver `../run_sj_perf.sh`).
Seed parity was not timed: `seed_rel16705` was OOM-killed at the 6 GB cap
on all four bench builds against the rebased tree
(`sj_perf/extra/build.b_*.seed.log`), although it built the repro at 2.6 GB
earlier the same day on the older base. The `me` read-only-leaf copy
(`add_read`, +0.24 us/call) cannot escape or alias and is a candidate for
elision (todo 1477).
This evidence is for base 85021fae3fd. The branch was later rebased onto
release `7365e0b8392`, where `returned_struct_free_v1.spl` gained
nested-field ownership checks (3d0ce048690) in functions this fix does not
touch. Red/green has not been re-run at the new tip.

## 2026-12-19 Re-verification at `c1f6d40415a5` (`p1-vp-mir-core`, Linux ARM64)

- **Binaries (`source_sha=c1f6d40415a5f415c2110f9bb93bbaccd9323a7c`, post-`d3269d4852f`):**
  - `STAGE2_TIP` (`sha256=7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`)
  - `SEED_TIP` (`sha256=59dced1d2b11f6fdb920ec5a9757dd0d3bbc44fc4c063c05c7fcf19a331a7c3b`)
- **Native reproducer (`STAGE2_TIP`):**
  - `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl`: `1/1` PASS (`23.60s`, `SIMPLE_BIN=$STAGE2_TIP`, `SIMPLE_MCDC_MODE=off` waiver so child `native-build` does not inject unrelated `mcdc/static_probe.spl`).
  - Direct `STAGE2_TIP native-build` of `SITE_J_SOURCE` printed `MUTSIB 7`, `CONTROL 7`, `MEKEEP 7`, `MERECV 5`, `MUTPARAM 101`, `RET 7`, `SINK 7`, `MERET 7`, `MEITEM 7`, `DONE`.
- **MIR prevention (`SEED_TIP --mode=interpreter`):**
  - `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_prevention_spec.spl`: `3/3` PASS (`62.03s`).
  - `test/01_unit/compiler/50.mir/struct_param_read_only_leaf_elision_spec.spl`: `4/4` PASS (`93.27s`).
- **Disposition:** Closed (`closed`).
