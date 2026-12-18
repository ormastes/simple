# Selfhost Plain Fn Receiver Prevention Specification

> Tests covering selfhost plain fn receiver value-copy prevention.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Selfhost Plain Fn Receiver Prevention Specification

## Scenarios

### selfhost plain fn receiver value-copy prevention

#### keeps plain-fn receiver value-copy contracts in interpreter_places and HIR specs

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val places = file_read("src/compiler/70.backend/backend/interpreter_places.spl")
expect(places.contains("struct field assignment through self is not written back to the caller")).to_equal(false)
expect(places).to_contain("Plain fn receivers stay local value copies")
expect(places).to_contain("ctx.env.store_binding(binding.scope_index, name, value)")

val slice4 = file_read("test/01_unit/compiler/backend/interpreter_backend_walker_slice4_spec.spl")
expect(slice4).to_contain("keeps self stores local in an ordinary struct method")
expect(slice4).to_contain(".to_equal(\"int:1\")")

val copyback = file_read("test/01_unit/compiler/backend/interpreter_free_me_receiver_copyback_hir_spec.spl")
expect(copyback).to_contain("A plain fn param or `self` store is a local write")
expect(copyback).to_contain("expect(ctx.env.lookup(\"owner\")).to_equal(Some(original))")
```

</details>

#### keeps scalar struct value copies isolated from caller binding

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val b = ScalarBox(x: 10)
var copy = b
copy.x = 99
expect(copy.x).to_equal(99)
expect(b.x).to_equal(10)
```

</details>

#### isolates scalar hops while carrying container writes in plain fn methods

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        expect(_pfn_hir_run(_PFN_ORACLE_PRELUDE + """
fn main() -> i64:
    var h1 = fu_outer()
    h1.hop_method(3)
    var h2 = fu_outer()
    val r2 = h2.hop_free_inner(3)
    var h3 = fu_outer()
    h3.hop_free_self(3)
    var h4 = fu_outer()
    h4.hop_mut(3)
    h1.inner.n * 10000 + r2 * 1000 + h2.inner.n * 100 + h2.inner.items.len() * 10 + h3.inner.n + h4.inner.n
""")).to_equal("int:3010")
```

</details>

#### carries plain fn add, add_and_hop, hop_deep, and hop_index container writes

<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        expect(_pfn_hir_run(_PFN_ORACLE_PRELUDE + """
fn main() -> i64:
    var d = FuDeep(mid: FuMid(inner: fu_box(0)), boxes: [fu_box(0)])
    d.hop_deep(3)
    d.hop_index(4)
    var b = FuBag(n: 0, items: [], inner: fu_box(0))
    b.add(1)
    b.add(2)
    var b2 = FuBag(n: 0, items: [], inner: fu_box(0))
    b2.add_and_hop(3)
    b2.set_n(4)
    d.mid.inner.n * 100000 + d.boxes[0].n * 10000 + b.items.len() * 1000 + b2.items.len() * 100 + b2.inner.n * 10 + b2.inner.items.len() * 2 + b2.n
""")).to_equal("int:42102")
```

</details>

#### isolates container replacements and preserves prior pushes in plain fn methods

<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        expect(_pfn_hir_run(_PFN_ORACLE_PRELUDE + """
fn main() -> i64:
    var r1 = fu_rep()
    r1.clear()
    var r2 = fu_rep()
    r2.swap()
    var r3 = fu_rep()
    r3.deep()
    var r4 = fu_rep()
    r4.push_then_replace(9)
    var r5 = fu_rep()
    r5.cond_replace(true)
    r5.loop_replace()
    var r6 = fu_rep()
    r6.whole()
    var r7 = fu_rep()
    val r7_read = r7.replace_and_read()
    r1.items.len() * 100000000 + r2.inner.n * 10000000 + r2.inner.xs.len() * 1000000 + r3.inner.xs.len() * 100000 + r4.items.len() * 10000 + r5.items.len() * 1000 + r6.items.len() * 100 + r7_read * 10 + r7.items.len()
""")).to_equal("int:212232232")
```

</details>

#### handles push_rhs, scalar_then_replace, multi-elem +=, by_match, fu_add, and absorb_push

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        expect(_pfn_hir_run(_PFN_ORACLE_PRELUDE + """
fn main() -> i64:
    var r8 = fu_rep()
    r8.scalar_then_replace()
    var r9 = fu_rep()
    r9.push_rhs(3)
    var r10 = fu_rep()
    r10.append_multi(4)
    r10.by_match(true)
    var d = fu_box(0)
    fu_add(d, 2)
    var a = fu_box(0)
    var c = fu_box(0)
    a.absorb_push(c)
    r8.inner.n * 1000000 + r8.inner.xs.len() * 100000 + r9.items.len() * 10000 + r10.items.len() * 1000 + d.items.len() * 100 + d.n * 10 + c.items.len()
""")).to_equal("int:1232101")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/backend/selfhost_plain_fn_receiver_prevention_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering selfhost plain fn receiver value-copy prevention.
- selfhost plain fn receiver value-copy prevention

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
