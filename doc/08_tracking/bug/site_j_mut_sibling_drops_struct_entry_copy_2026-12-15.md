# site_j_mut_sibling_drops_struct_entry_copy_2026-12-15 — plain struct param aliases the caller beside a `mut` sibling

**Severity:** P1 (silent value-semantics hole, native/self-hosted lane)
**Status:** open (reproduced; not fixed in this lane)
**Found by:** Fable perf/mem audit follow-up, 2026-12-15
**Spec:** `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl` (expected red; UNEXECUTED -- its Stage 2 `run` was OOM-killed at the 6 GB cap in `phase=hir` after ~10 min, see interpreter_copyout_specs_near_6gb_2026-12-15)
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

## Fix direction (not applied in this lane)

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
