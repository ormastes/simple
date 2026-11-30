# needed_instance_v1_spec

> Purpose: pin the behaviour contract of the `needed-instance|` TLDR companion

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 95 | 95 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# needed_instance_v1_spec

Purpose: pin the behaviour contract of the `needed-instance|` TLDR companion

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Plan | doc/03_plan/language/type_system/no_any_inference_plan.md (table S3-F0..F10, row S3-F2) |
| Design | doc/05_design/compiler/cache/generic_instance_tldr_trace.md (sections 3, 4, 5, 9, 14) |
| Research | doc/01_research/compiler/compile_speed/mono_instance_census_2026-10-19.md (instance census this stage serves) |
| Source | `test/01_unit/compiler/cache/needed_instance_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: pin the behaviour contract of the `needed-instance|` TLDR companion
section (plan stage S3-F2, the consumer half of generic-instance
traceability). A module's section lists its DIRECT generic needs: one row per
distinct concrete key, each row carrying every origin (module, span, cause,
admission) that asked for it, the replay data an instance task needs to start
(template module and symbol, constraint root, profile digest, active guard
root), and a completeness state. Needs reached only through a template's open
needs are not stored here. The producer that turns generic uses into rows,
`produce_needed_instance_set_v1`, lives in
`compiler.types.generic_subst.generic_concrete_view_v1` and is specified in
`test/01_unit/compiler/30.types/generic_subst/generic_concrete_view_v1_spec.spl`;
this spec builds rows directly.

Audience: compiler-cache maintainers who consume the section to decide which
instances a module needs, and reviewers of two owner rules: `any` exists only
in unsafe and script code, and a build that needs code from an incomplete set
fails closed.

Scope: the row and origin rules, the canonical set (merge, sort, collision),
the two digests (invalidation digest versus section seal), the sealed wire
codec with its 16 MiB bound, and the companion entry lookup.

Assumptions: spans and causes are validated by the leaf module
`generic_open_need_v1`, as are type-key shape and the admission texts; a row's
concrete key is the `concrete_tldr_key_v1` of its template id, args id and
three roots.

Limitations: evidence is Rust-seed interpreter runs only; no native or
self-hosted run exists for this module yet.

Verification and troubleshooting: run this spec with the seed's `test`
command. A failing wire-literal scenario means the documented layout
`<seal> <magic> <state> <digest> <row>*` (eleven-frame v2 row, five-frame origin)
changed, which invalidates every stored companion. The byte-bound scenarios
build a 16 MiB text and take a noticeable share of the run.

**Research:** doc/01_research/compiler/compile_speed/mono_instance_census_2026-10-19.md (instance census this stage serves)
**Architecture:** doc/04_architecture/generic_rr_hir_variant_obj.md (generic template facets and instance objects)
**Plan:** doc/03_plan/language/type_system/no_any_inference_plan.md (table S3-F0..F10, row S3-F2)
**Design:** doc/05_design/compiler/cache/generic_instance_tldr_trace.md (sections 3, 4, 5, 9, 14)

| Requirement | Source sentence |
|---|---|
| REQ-NI-1 | plan S3-F2: module B using `Box<i64>` twice and `Box<text>` once writes two rows with three origins (row level here) |
| REQ-NI-2 | plan S3-F2: an unresolved use marks the set incomplete, and the state survives the wire |
| REQ-NI-3 | design 4: moving or re-tracing a use does not change the invalidation digest |
| REQ-NI-4 | design 4: a damaged or non-canonical section is a miss, never an empty set |
| REQ-NI-5 | owner rule: `any` only in unsafe and script code, refused at encode and at decode |
| REQ-NI-6 | design 4: a row carries what a replay needs, and that data is part of the row identity |
| REQ-NI-7 | design 9: a section is at most 16 MiB, seal included, on encode and on decode; decode checks before any frame is read |
| REQ-NI-8 | design 4: the args id is recomputed from the stored parameter kinds and argument keys, and every root is an admissible digest |

## Scenarios

### needed-instance companion section (plan S3-F2)

#### acceptance: module B asks for Box<i64> twice and Box<text> once

#### writes two rows holding three origins and round-trips through the companion

- module B asks for Box<i64> at two places and Box<text> at one
   - Exec capture: after_step
- two rows come out, sorted by concrete key
   - Expected: is_complete(set) is true
   - Expected: set.rows.len() equals `TWO_ROWS`
   - Expected: set.rows[0].concrete_key < set.rows[1].concrete_key is true
   - Expected: rows_with_key(set, key_i64).len() equals `ONE_ROW`
   - Expected: rows_with_key(set, key_text).len() equals `ONE_ROW`
- Box<i64> keeps both origins sorted by span, Box<text> keeps one
   - Expected: i64_row.origins.len() equals `TWO_ORIGINS`
   - Expected: i64_row.origins[0].span.start.value equals `FIRST_I64_USE_AT`
   - Expected: i64_row.origins[1].span.start.value equals `SECOND_I64_USE_AT`
   - Expected: i64_row.origins[0].module_id equals `MODULE_B`
   - Expected: text_row.origins.len() equals `ONE_ORIGIN`
   - Expected: text_row.origins[0].span.start.value equals `TEXT_USE_AT`
   - Expected: i64_row.origins.len() + text_row.origins.len() equals `THREE_ORIGINS`
   - Expected: i64_row.template_module equals `TEMPLATE_MODULE`
   - Expected: i64_row.template_symbol equals `TEMPLATE_SYMBOL`
   - Expected: i64_row.arg_keys[0] equals `I64_KEY`
- the companion entry starts with the section prefix
   - Expected: entry.starts_with("needed-instance|") is true
- decoding it among other sections gives the same rows, origins and digest
   - Expected: back.digest equals `set.digest`
   - Expected: is_complete(back) is true
   - Expected: back.rows.len() equals `TWO_ROWS`
   - Expected: back.rows[0].concrete_key equals `set.rows[0].concrete_key`
   - Expected: back.rows[1].concrete_key equals `set.rows[1].concrete_key`
   - Expected: back_i64.origins.len() equals `TWO_ORIGINS`
   - Expected: back_i64.origins[1].span.end.value equals `SECOND_I64_USE_AT + USE_WIDTH`
   - Expected: back_i64.origins[1].cause equals `construct`
- decode then encode is byte identical
   - Expected: needed_instance_companion_section_v1(back).unwrap() equals `entry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 48 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-1 REQ-SSPEC-COMPILER
step("module B asks for Box<i64> at two places and Box<text> at one")
val set = built([
    box_row(I64_KEY, use_at(FIRST_I64_USE_AT)),
    box_row(TEXT_KEY, use_at(TEXT_USE_AT)),
    box_row(I64_KEY, use_at(SECOND_I64_USE_AT))])

step("two rows come out, sorted by concrete key")
val key_i64 = box_key(I64_KEY)
val key_text = box_key(TEXT_KEY)
expect(is_complete(set)).to_equal(true)
expect(set.rows.len()).to_equal(TWO_ROWS)
expect(set.rows[0].concrete_key < set.rows[1].concrete_key).to_equal(true)
expect(rows_with_key(set, key_i64).len()).to_equal(ONE_ROW)
expect(rows_with_key(set, key_text).len()).to_equal(ONE_ROW)

step("Box<i64> keeps both origins sorted by span, Box<text> keeps one")
val i64_row = rows_with_key(set, key_i64)[0]
val text_row = rows_with_key(set, key_text)[0]
expect(i64_row.origins.len()).to_equal(TWO_ORIGINS)
expect(i64_row.origins[0].span.start.value).to_equal(FIRST_I64_USE_AT)
expect(i64_row.origins[1].span.start.value).to_equal(SECOND_I64_USE_AT)
expect(i64_row.origins[0].module_id).to_equal(MODULE_B)
expect(text_row.origins.len()).to_equal(ONE_ORIGIN)
expect(text_row.origins[0].span.start.value).to_equal(TEXT_USE_AT)
expect(i64_row.origins.len() + text_row.origins.len()).to_equal(THREE_ORIGINS)
expect(i64_row.template_module).to_equal(TEMPLATE_MODULE)
expect(i64_row.template_symbol).to_equal(TEMPLATE_SYMBOL)
expect(i64_row.arg_keys[0]).to_equal(I64_KEY)

step("the companion entry starts with the section prefix")
val entry = needed_instance_companion_section_v1(set).unwrap()
expect(entry.starts_with("needed-instance|")).to_equal(true)

step("decoding it among other sections gives the same rows, origins and digest")
val back = needed_instance_set_of_companion_v1(["summary|x", entry]).unwrap()
expect(back.digest).to_equal(set.digest)
expect(is_complete(back)).to_equal(true)
expect(back.rows.len()).to_equal(TWO_ROWS)
expect(back.rows[0].concrete_key).to_equal(set.rows[0].concrete_key)
expect(back.rows[1].concrete_key).to_equal(set.rows[1].concrete_key)
val back_i64 = rows_with_key(back, key_i64)[0]
expect(back_i64.origins.len()).to_equal(TWO_ORIGINS)
expect(back_i64.origins[1].span.end.value).to_equal(SECOND_I64_USE_AT + USE_WIDTH)
expect(back_i64.origins[1].cause).to_equal("construct")

step("decode then encode is byte identical")
expect(needed_instance_companion_section_v1(back).unwrap()).to_equal(entry)
```

</details>

#### completeness is part of the identity

#### complete and incomplete sets with equal rows differ in digest and wire bytes and keep their state

- build the same row once as complete and once as incomplete
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: complete.digest == incomplete.digest is false
   - Expected: wire_of(complete) == wire_of(incomplete) is false
   - Expected: is_incomplete(back) is true
   - Expected: back.digest equals `incomplete.digest`
   - Expected: is_complete(back_complete) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-2
step("build the same row once as complete and once as incomplete")
val rows = [good_row()]
val complete = build_needed_instance_set_v1(rows, NeededInstanceCompletenessV1.Complete).unwrap()
val incomplete = build_needed_instance_set_v1(rows, NeededInstanceCompletenessV1.Incomplete).unwrap()
expect(complete.digest == incomplete.digest).to_equal(false)
expect(wire_of(complete) == wire_of(incomplete)).to_equal(false)
val back = needed_instance_section_decode_v1(wire_of(incomplete)).unwrap()
expect(is_incomplete(back)).to_equal(true)
expect(back.digest).to_equal(incomplete.digest)
val back_complete = needed_instance_section_decode_v1(wire_of(complete)).unwrap()
expect(is_complete(back_complete)).to_equal(true)
```

</details>

#### two digests: invalidation digest versus section seal

#### moving a use, re-tracing it, changing its admission or adding an origin changes the bytes but not the invalidation digest

- build the base set and five variants that only change trace data of the origin
   - Exec capture: after_step
   - Evidence: execution result verified by 10 expected checks
   - Expected: moved.digest equals `base.digest`
   - Expected: retraced.digest equals `base.digest`
   - Expected: other_module.digest equals `base.digest`
   - Expected: readmitted.digest equals `base.digest`
   - Expected: second_origin.digest equals `base.digest`
   - Expected: wire_of(moved) == wire_of(base) is false
   - Expected: wire_of(retraced) == wire_of(base) is false
   - Expected: wire_of(other_module) == wire_of(base) is false
   - Expected: wire_of(readmitted) == wire_of(base) is false
   - Expected: wire_of(second_origin) == wire_of(base) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-3
step("build the base set and five variants that only change trace data of the origin")
val base = built([simple_row("k1", org("pkg.b", 1, 2, "call"))])
val moved = built([simple_row("k1", org("pkg.b", 7, 9, "call"))])
val retraced = built([simple_row("k1", org("pkg.b", 1, 2, "field"))])
val other_module = built([simple_row("k1", org("pkg.c", 1, 2, "call"))])
val readmitted = built([simple_row("k1", org_as("pkg.b", 1, 2, "call", UNSAFE))])
val second_origin = built([mkrow("t-k1", [I64_KEY],
    [org("pkg.b", 1, 2, "call"), org("pkg.b", 5, 6, "call")])])
expect(moved.digest).to_equal(base.digest)
expect(retraced.digest).to_equal(base.digest)
expect(other_module.digest).to_equal(base.digest)
expect(readmitted.digest).to_equal(base.digest)
expect(second_origin.digest).to_equal(base.digest)
expect(wire_of(moved) == wire_of(base)).to_equal(false)
expect(wire_of(retraced) == wire_of(base)).to_equal(false)
expect(wire_of(other_module) == wire_of(base)).to_equal(false)
expect(wire_of(readmitted) == wire_of(base)).to_equal(false)
expect(wire_of(second_origin) == wire_of(base)).to_equal(false)
```

</details>

#### a new key or a flipped completeness changes the invalidation digest

- add a second key to one set and flip the completeness of another
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: more.digest == base.digest is false
   - Expected: flipped.digest == base.digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("add a second key to one set and flip the completeness of another")
val base = built([simple_row("k1", org("pkg.b", 1, 2, "call"))])
val more = built([simple_row("k1", org("pkg.b", 1, 2, "call")), simple_row("k2", org("pkg.b", 3, 4, "call"))])
val flipped = build_needed_instance_set_v1(base.rows, NeededInstanceCompletenessV1.Incomplete).unwrap()
expect(more.digest == base.digest).to_equal(false)
expect(flipped.digest == base.digest).to_equal(false)
```

</details>

#### the digest function agrees with the built set

- recompute the digest from the rows of a built set
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: needed_instance_set_digest_v1(base.rows, NeededInstanceCompletenessV1.Complete) equals `base.digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("recompute the digest from the rows of a built set")
val base = built([simple_row("k1", org("pkg.b", 1, 2, "call"))])
expect(needed_instance_set_digest_v1(base.rows, NeededInstanceCompletenessV1.Complete)).to_equal(base.digest)
```

</details>

#### replay data is part of the row identity

#### each of the six replay fields moves the invalidation digest

- build one set per changed field: module (with its own symbol, as the owner rule ties them), symbol, parameter kind, constraint root, profile digest, guard root
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: other_module.digest == base.digest is false
   - Expected: other_symbol.digest == base.digest is false
   - Expected: other_kind.digest == base.digest is false
   - Expected: other_constraint.digest == base.digest is false
   - Expected: other_profile.digest == base.digest is false
   - Expected: other_guard.digest == base.digest is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-6
step("build one set per changed field: module (with its own symbol, as the owner rule ties them), symbol, parameter kind, constraint root, profile digest, guard root")
val origin = [org("pkg.b", 1, 2, "call")]
val other = root_of("other")
val base = built([row_full("t1", [TYPE], "pkg.a", "pkg.a.Box", CONSTRAINT_ROOT, PROFILE, GUARD, [I64_KEY], origin)])
val other_module = built([row_full("t1", [TYPE], "pkg.z", "pkg.z.Box", CONSTRAINT_ROOT, PROFILE, GUARD, [I64_KEY], origin)])
val other_symbol = built([row_full("t1", [TYPE], "pkg.a", "pkg.a.Other", CONSTRAINT_ROOT, PROFILE, GUARD, [I64_KEY], origin)])
val other_kind = built([row_full("t1", [CONST], "pkg.a", "pkg.a.Box", CONSTRAINT_ROOT, PROFILE, GUARD, [I64_KEY], origin)])
val other_constraint = built([row_full("t1", [TYPE], "pkg.a", "pkg.a.Box", other, PROFILE, GUARD, [I64_KEY], origin)])
val other_profile = built([row_full("t1", [TYPE], "pkg.a", "pkg.a.Box", CONSTRAINT_ROOT, other, GUARD, [I64_KEY], origin)])
val other_guard = built([row_full("t1", [TYPE], "pkg.a", "pkg.a.Box", CONSTRAINT_ROOT, PROFILE, other, [I64_KEY], origin)])
expect(other_module.digest == base.digest).to_equal(false)
expect(other_symbol.digest == base.digest).to_equal(false)
expect(other_kind.digest == base.digest).to_equal(false)
expect(other_constraint.digest == base.digest).to_equal(false)
expect(other_profile.digest == base.digest).to_equal(false)
expect(other_guard.digest == base.digest).to_equal(false)
```

</details>

#### the key does not cover module and symbol, so one key with another module collides

- build module pkg.a with symbol pkg.a.Box and module pkg.b with symbol pkg.b.Box under one key computed from the same template id, args id and roots
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: a.concrete_key equals `b.concrete_key`
   - Expected: build_error([a, b]) equals `"two needed instances share concrete key " + a.concrete_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build module pkg.a with symbol pkg.a.Box and module pkg.b with symbol pkg.b.Box under one key computed from the same template id, args id and roots")
val a = good_row()
val b = row_full("t1", [TYPE], "pkg.b", "pkg.b.Box", CONSTRAINT_ROOT, PROFILE, GUARD, [I64_KEY], [org(MODULE_B, 1, 2, "call")])
expect(a.concrete_key).to_equal(b.concrete_key)
expect(build_error([a, b])).to_equal("two needed instances share concrete key " + a.concrete_key)
```

</details>

#### the same key with another template symbol is a key collision

- build two rows of module pkg.a under one key, one naming symbol pkg.a.Box and one pkg.a.Other
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: build_error([a, b]) equals `"two needed instances share concrete key " + a.concrete_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build two rows of module pkg.a under one key, one naming symbol pkg.a.Box and one pkg.a.Other")
val a = good_row()
val b = row_full("t1", [TYPE], "pkg.a", "pkg.a.Other", CONSTRAINT_ROOT, PROFILE, GUARD, [I64_KEY], [org(MODULE_B, 1, 2, "call")])
expect(build_error([a, b])).to_equal("two needed instances share concrete key " + a.concrete_key)
```

</details>

#### rule: a row names its template

#### an origin check accepts a well-formed origin

- check an origin that names a module, a known cause and a sound span
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: needed_instance_origin_check_v1(org_as("pkg.b", 1, 2, "bound-dispatch", SCRIPT)).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check an origin that names a module, a known cause and a sound span")
expect(needed_instance_origin_check_v1(org_as("pkg.b", 1, 2, "bound-dispatch", SCRIPT)).is_ok()).to_equal(true)
```

</details>

#### a row without a template id is refused

- check a row whose template id is empty
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `needed instance has no template id`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose template id is empty")
var bad = good_row()
bad.template_id = ""
expect(check_error(bad)).to_equal("needed instance has no template id")
```

</details>

#### a row without an args id is refused

- check a row whose args id is empty
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `needed instance has no args id`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose args id is empty")
var bad = good_row()
bad.args_id = ""
expect(check_error(bad)).to_equal("needed instance has no args id")
```

</details>

#### a row without a template module is refused

- check a row whose template module is empty
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `needed instance names no template module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose template module is empty")
var bad = good_row()
bad.template_module = ""
expect(check_error(bad)).to_equal("needed instance names no template module")
```

</details>

#### a row without a template symbol is refused

- check a row whose template symbol is empty
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `needed instance names no template symbol`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose template symbol is empty")
var bad = good_row()
bad.template_symbol = ""
expect(check_error(bad)).to_equal("needed instance names no template symbol")
```

</details>

#### rule: the template module owns the template symbol

#### an ancestor of the symbol's module does not own the symbol

- check a row naming module pkg, an ancestor of pkg.a, for the symbol pkg.a.Box
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(foreign_row("pkg", "pkg.a.Box")) equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-6
step("check a row naming module pkg, an ancestor of pkg.a, for the symbol pkg.a.Box")
expect(check_error(foreign_row("pkg", "pkg.a.Box"))).to_equal(OWNER_TEXT)
```

</details>

#### a text prefix of the module is not an ancestor and owns nothing

- check a row naming module pkg.a for the symbol pkg.ab.Box
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(foreign_row("pkg.a", "pkg.ab.Box")) equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row naming module pkg.a for the symbol pkg.ab.Box")
expect(check_error(foreign_row("pkg.a", "pkg.ab.Box"))).to_equal(OWNER_TEXT)
```

</details>

#### an unrelated module does not own the symbol

- check a row naming module pkg.z for the symbol pkg.a.Box
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(foreign_row("pkg.z", "pkg.a.Box")) equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row naming module pkg.z for the symbol pkg.a.Box")
expect(check_error(foreign_row("pkg.z", "pkg.a.Box"))).to_equal(OWNER_TEXT)
```

</details>

#### a symbol with a nested name is not owned by the module that prefixes it

- check a row naming module pkg.a for the symbol pkg.a.Box.Inner
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(foreign_row("pkg.a", "pkg.a.Box.Inner")) equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row naming module pkg.a for the symbol pkg.a.Box.Inner")
expect(check_error(foreign_row("pkg.a", "pkg.a.Box.Inner"))).to_equal(OWNER_TEXT)
```

</details>

#### the rule sits after the emptiness rules and before the key rule

- an empty module and a foreign symbol: the emptiness rule speaks first
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(foreign_row("", "pkg.a.Box")) equals `needed instance names no template module`
- an empty symbol and a foreign module: the emptiness rule speaks first
   - Expected: check_error(foreign_row("pkg.z", "")) equals `needed instance names no template symbol`
- a foreign symbol and a wrong key: the owner rule speaks first
   - Expected: check_error(both) equals `OWNER_TEXT`
- an owned symbol and a wrong key: the key rule speaks
   - Expected: check_error(key_only) equals `KEY_MISMATCH_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("an empty module and a foreign symbol: the emptiness rule speaks first")
expect(check_error(foreign_row("", "pkg.a.Box"))).to_equal("needed instance names no template module")
step("an empty symbol and a foreign module: the emptiness rule speaks first")
expect(check_error(foreign_row("pkg.z", ""))).to_equal("needed instance names no template symbol")
step("a foreign symbol and a wrong key: the owner rule speaks first")
var both = foreign_row("pkg.z", "pkg.a.Box")
both.concrete_key = "sha256:not-the-key"
expect(check_error(both)).to_equal(OWNER_TEXT)
step("an owned symbol and a wrong key: the key rule speaks")
var key_only = good_row()
key_only.concrete_key = "sha256:not-the-key"
expect(check_error(key_only)).to_equal(KEY_MISMATCH_TEXT)
```

</details>

#### set build refuses a row whose module does not own its symbol

- build a set from one good row and one row with an unrelated module
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: build_error([good_row(), foreign_row("pkg.z", "pkg.a.Box")]) equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build a set from one good row and one row with an unrelated module")
expect(build_error([good_row(), foreign_row("pkg.z", "pkg.a.Box")])).to_equal(OWNER_TEXT)
```

</details>

#### the encoder refuses a set holding a row whose module does not own its symbol

- encode a set whose only row names module pkg for the symbol pkg.a.Box
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needed_instance_section_encode_v1(bad).unwrap_err() equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("encode a set whose only row names module pkg for the symbol pkg.a.Box")
val bad = NeededInstanceSetV1(rows: [foreign_row("pkg", "pkg.a.Box")],
    completeness: NeededInstanceCompletenessV1.Complete, digest: "d")
expect(needed_instance_section_encode_v1(bad).unwrap_err()).to_equal(OWNER_TEXT)
```

</details>

#### the decoder refuses a hand-sealed row whose module does not own its symbol

- decode a hand-sealed row naming module pkg.z for the symbol pkg.a.Box
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values(foreign_symbol_values("pkg.z", "pkg.a.Box"))) equals `OWNER_TEXT`
- decode a hand-sealed row naming module pkg for the symbol pkg.a.Box
   - Expected: decode_error(tampered_values(foreign_symbol_values("pkg", "pkg.a.Box"))) equals `OWNER_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a hand-sealed row naming module pkg.z for the symbol pkg.a.Box")
expect(decode_error(tampered_values(foreign_symbol_values("pkg.z", "pkg.a.Box")))).to_equal(OWNER_TEXT)
step("decode a hand-sealed row naming module pkg for the symbol pkg.a.Box")
expect(decode_error(tampered_values(foreign_symbol_values("pkg", "pkg.a.Box")))).to_equal(OWNER_TEXT)
```

</details>

#### rule: the args id describes the kinds and argument keys

#### an args id naming Box<Any> over argument keys that say i64 is refused, though its key matches

- compute the args id of Box<Any> and a concrete key from it, then store the argument key c3:i64
   - Text capture: after_step
- the key rule alone would accept it; the args rule refuses it
   - Expected: lying.arg_keys[0] equals `I64_KEY`
   - Expected: check_error(lying) equals `ARGS_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-8
step("compute the args id of Box<Any> and a concrete key from it, then store the argument key c3:i64")
val any_args = generic_args_id_v1([TYPE], [ANY_KEY])
var lying = good_row()
lying.args_id = any_args
lying.concrete_key = concrete_tldr_key_v1(lying.template_id, any_args, CONSTRAINT_ROOT, PROFILE, GUARD)
lying.origins = [org_as("pkg.b", 1, 2, "call", UNSAFE)]
step("the key rule alone would accept it; the args rule refuses it")
expect(lying.arg_keys[0]).to_equal(I64_KEY)
expect(check_error(lying)).to_equal(ARGS_TEXT)
```

</details>

#### the decoder refuses the same lying row, hand-sealed

- hand-seal a row whose args id and key name Box<Any> but whose argument key is c3:i64
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values(values)) equals `ARGS_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-4
step("hand-seal a row whose args id and key name Box<Any> but whose argument key is c3:i64")
val any_args = generic_args_id_v1([TYPE], [ANY_KEY])
val v = good_row_values()
val key = concrete_tldr_key_v1(v[1], any_args, CONSTRAINT_ROOT, PROFILE, GUARD)
val values = [key, v[1], any_args, v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10]]
expect(decode_error(tampered_values(values))).to_equal(ARGS_TEXT)
```

</details>

#### an args id of other argument keys is refused, so one key can no longer hold two argument lists

- take the row for Box<i64> and replace its argument key by c4:text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(relabelled) equals `ARGS_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("take the row for Box<i64> and replace its argument key by c4:text")
var relabelled = good_row()
relabelled.arg_keys = [TEXT_KEY]
expect(check_error(relabelled)).to_equal(ARGS_TEXT)
```

</details>

#### a const parameter kind is accepted and is part of the args id

- build the row for one argument once with kind type and once with kind const
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needed_instance_row_check_v1(as_const).is_ok() is true
   - Expected: as_const.args_id == good_row().args_id is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build the row for one argument once with kind type and once with kind const")
val as_const = row_full("t1", [CONST], TEMPLATE_MODULE, TEMPLATE_SYMBOL, CONSTRAINT_ROOT, PROFILE, GUARD,
    [I64_KEY], [use_at(1)])
expect(needed_instance_row_check_v1(as_const).is_ok()).to_equal(true)
expect(as_const.args_id == good_row().args_id).to_equal(false)
```

</details>

#### an unknown parameter kind is refused

- check a row whose only parameter kind is 'lifetime'
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `unknown parameter kind 'lifetime'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose only parameter kind is 'lifetime'")
val bad = row_full("t1", ["lifetime"], TEMPLATE_MODULE, TEMPLATE_SYMBOL, CONSTRAINT_ROOT, PROFILE, GUARD,
    [I64_KEY], [use_at(1)])
expect(check_error(bad)).to_equal("unknown parameter kind 'lifetime'")
```

</details>

#### a kind list of another length than the argument keys is refused

- check a row with two kinds for one argument key
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `needed instance has 2 parameter kind(s) for 1 argument(s)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row with two kinds for one argument key")
var bad = good_row()
bad.param_kinds = [TYPE, TYPE]
expect(check_error(bad)).to_equal("needed instance has 2 parameter kind(s) for 1 argument(s)")
```

</details>

#### the decoder refuses a kind list that is not framed

- decode a hand-sealed row whose kind frame is plain text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], "zz", v[9], v[10]])) equals `FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a hand-sealed row whose kind frame is plain text")
val v = good_row_values()
expect(decode_error(tampered_values([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], "zz", v[9], v[10]]))).to_equal(FRAME_TEXT)
```

</details>

#### rule: the three roots are admissible digests

#### an empty or untagged constraint root is refused

- check rows whose constraint root is empty and plain text
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: check_error(empty) equals `constraint root is not an admissible digest`
   - Expected: check_error(plain) equals `constraint root is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-8
step("check rows whose constraint root is empty and plain text")
val empty = row_full("t1", [TYPE], TEMPLATE_MODULE, TEMPLATE_SYMBOL, "", PROFILE, GUARD, [I64_KEY], [use_at(1)])
expect(check_error(empty)).to_equal("constraint root is not an admissible digest")
val plain = row_full("t1", [TYPE], TEMPLATE_MODULE, TEMPLATE_SYMBOL, "c", PROFILE, GUARD, [I64_KEY], [use_at(1)])
expect(check_error(plain)).to_equal("constraint root is not an admissible digest")
```

</details>

#### a profile digest of an unknown algorithm is refused

- check a row whose profile digest is tagged with the unknown algorithm md0
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `profile digest is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose profile digest is tagged with the unknown algorithm md0")
val bad = row_full("t1", [TYPE], TEMPLATE_MODULE, TEMPLATE_SYMBOL, CONSTRAINT_ROOT, "md0:00", GUARD, [I64_KEY], [use_at(1)])
expect(check_error(bad)).to_equal("profile digest is not an admissible digest")
```

</details>

#### a guard root with the wrong digest width is refused

- check a row whose guard root is sha256 with only two hex digits
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `active guard root is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose guard root is sha256 with only two hex digits")
val bad = row_full("t1", [TYPE], TEMPLATE_MODULE, TEMPLATE_SYMBOL, CONSTRAINT_ROOT, PROFILE, "sha256:00", [I64_KEY], [use_at(1)])
expect(check_error(bad)).to_equal("active guard root is not an admissible digest")
```

</details>

#### a well-formed digest of an algorithm that is not collision resistant is refused

- check a row whose constraint root is crc32:deadbeef and one whose guard root is an xxh3-64 digest
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: check_error(crc) equals `constraint root is not an admissible digest`
   - Expected: check_error(xxh) equals `active guard root is not an admissible digest`
- the shared check refuses crc32 by its role
   - Expected: needed_instance_root_check_v1("profile digest", "crc32:deadbeef").unwrap_err() equals `profile digest is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose constraint root is crc32:deadbeef and one whose guard root is an xxh3-64 digest")
val crc = row_full("t1", [TYPE], TEMPLATE_MODULE, TEMPLATE_SYMBOL, "crc32:deadbeef", PROFILE, GUARD, [I64_KEY], [use_at(1)])
expect(check_error(crc)).to_equal("constraint root is not an admissible digest")
val xxh = row_full("t1", [TYPE], TEMPLATE_MODULE, TEMPLATE_SYMBOL, CONSTRAINT_ROOT, PROFILE, "xxh3-64:0011223344556677", [I64_KEY], [use_at(1)])
expect(check_error(xxh)).to_equal("active guard root is not an admissible digest")
step("the shared check refuses crc32 by its role")
expect(needed_instance_root_check_v1("profile digest", "crc32:deadbeef").unwrap_err()).to_equal("profile digest is not an admissible digest")
```

</details>

#### the root check names the role and returns the root it admits

- check one admissible root and one bad one
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needed_instance_root_check_v1("constraint root", CONSTRAINT_ROOT).unwrap() equals `CONSTRAINT_ROOT`
   - Expected: needed_instance_root_check_v1("x", "nope").unwrap_err() equals `x is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check one admissible root and one bad one")
expect(needed_instance_root_check_v1("constraint root", CONSTRAINT_ROOT).unwrap()).to_equal(CONSTRAINT_ROOT)
expect(needed_instance_root_check_v1("x", "nope").unwrap_err()).to_equal("x is not an admissible digest")
```

</details>

#### rule: the key describes the row

#### a key that no longer matches template id or any root is refused

- change the template id after the key was computed
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(by_template) equals `KEY_MISMATCH_TEXT`
- change the constraint root after the key was computed
   - Expected: check_error(by_constraint) equals `KEY_MISMATCH_TEXT`
- change the profile digest after the key was computed
   - Expected: check_error(by_profile) equals `KEY_MISMATCH_TEXT`
- change the active guard root after the key was computed
   - Expected: check_error(by_guard) equals `KEY_MISMATCH_TEXT`
- replace the key by a plainly wrong one
   - Expected: check_error(by_key) equals `KEY_MISMATCH_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("change the template id after the key was computed")
var by_template = good_row()
by_template.template_id = "t-other"
expect(check_error(by_template)).to_equal(KEY_MISMATCH_TEXT)
step("change the constraint root after the key was computed")
var by_constraint = good_row()
by_constraint.constraint_root = root_of("other")
expect(check_error(by_constraint)).to_equal(KEY_MISMATCH_TEXT)
step("change the profile digest after the key was computed")
var by_profile = good_row()
by_profile.profile_digest = root_of("other")
expect(check_error(by_profile)).to_equal(KEY_MISMATCH_TEXT)
step("change the active guard root after the key was computed")
var by_guard = good_row()
by_guard.active_guard_root = root_of("other")
expect(check_error(by_guard)).to_equal(KEY_MISMATCH_TEXT)
step("replace the key by a plainly wrong one")
var by_key = good_row()
by_key.concrete_key = "sha256:not-the-key"
expect(check_error(by_key)).to_equal(KEY_MISMATCH_TEXT)
```

</details>

#### a row whose key is empty is refused the same way

- check a row whose concrete key is empty
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(bad) equals `KEY_MISMATCH_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose concrete key is empty")
var bad = good_row()
bad.concrete_key = ""
expect(check_error(bad)).to_equal(KEY_MISMATCH_TEXT)
```

</details>

#### rule: a row has well-formed origins

#### a row without an origin is refused

- check a row with an empty origin list
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", [I64_KEY], [])) equals `needed instance has no origin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row with an empty origin list")
expect(check_error(mkrow("t1", [I64_KEY], []))).to_equal("needed instance has no origin")
```

</details>

#### an origin without a module is refused

- check a row whose only origin names no module
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", [I64_KEY], [org("", 1, 2, "call")])) equals `origin names no module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose only origin names no module")
expect(check_error(mkrow("t1", [I64_KEY], [org("", 1, 2, "call")]))).to_equal("origin names no module")
```

</details>

#### an origin with an unknown cause is refused

- check a row whose only origin has the cause 'jump'
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", [I64_KEY], [org("pkg.b", 1, 2, "jump")])) equals `unknown need cause 'jump'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose only origin has the cause 'jump'")
expect(check_error(mkrow("t1", [I64_KEY], [org("pkg.b", 1, 2, "jump")]))).to_equal("unknown need cause 'jump'")
```

</details>

#### an origin whose span starts before the source is refused

- check a row whose only origin starts at offset -1
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", [I64_KEY], [org("pkg.b", -1, 2, "call")])) equals `span starts before the source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose only origin starts at offset -1")
expect(check_error(mkrow("t1", [I64_KEY], [org("pkg.b", -1, 2, "call")]))).to_equal("span starts before the source")
```

</details>

#### an origin whose span ends before it starts is refused

- check a row whose only origin runs from 5 back to 2
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", [I64_KEY], [org("pkg.b", 5, 2, "call")])) equals `span ends before it starts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose only origin runs from 5 back to 2")
expect(check_error(mkrow("t1", [I64_KEY], [org("pkg.b", 5, 2, "call")]))).to_equal("span ends before it starts")
```

</details>

#### a bad second row refuses the whole set

- build a set from one good row and one row without an origin
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: build_error([good, bad]) equals `needed instance has no origin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build a set from one good row and one row without an origin")
val good = simple_row("k1", org("pkg.b", 1, 2, "call"))
val bad = mkrow("t-k2", [I64_KEY], [])
expect(build_error([good, bad])).to_equal("needed instance has no origin")
```

</details>

#### rule: argument keys are closed type keys that every origin may write

#### an open argument key (a variable or the unknown type) is refused

- check a row whose argument key is the variable v1:U
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", ["v1:U"], [use_at(1)])) equals `NOT_CLOSED_TEXT`
- check a row whose argument key is the unknown type c1:?
   - Expected: check_error(mkrow("t1", ["c1:?"], [use_at(1)])) equals `NOT_CLOSED_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-5
step("check a row whose argument key is the variable v1:U")
expect(check_error(mkrow("t1", ["v1:U"], [use_at(1)]))).to_equal(NOT_CLOSED_TEXT)
step("check a row whose argument key is the unknown type c1:?")
expect(check_error(mkrow("t1", ["c1:?"], [use_at(1)]))).to_equal(NOT_CLOSED_TEXT)
```

</details>

#### a malformed argument key is refused

- check a row whose argument key is plain text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", ["zz"], [use_at(1)])) equals `NOT_A_KEY_TEXT`
- check a row whose argument key is empty
   - Expected: check_error(mkrow("t1", [I64_KEY, ""], [use_at(1)])) equals `NOT_A_KEY_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose argument key is plain text")
expect(check_error(mkrow("t1", ["zz"], [use_at(1)]))).to_equal(NOT_A_KEY_TEXT)
step("check a row whose argument key is empty")
expect(check_error(mkrow("t1", [I64_KEY, ""], [use_at(1)]))).to_equal(NOT_A_KEY_TEXT)
```

</details>

#### an any argument written from safe code is refused

- check a row whose argument key is c3:Any and whose only origin is safe code
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mkrow("t1", [ANY_KEY], [org_as("pkg.b", 1, 2, "call", SAFE)])) equals `ANY_SAFE_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row whose argument key is c3:Any and whose only origin is safe code")
expect(check_error(mkrow("t1", [ANY_KEY], [org_as("pkg.b", 1, 2, "call", SAFE)]))).to_equal(ANY_SAFE_TEXT)
```

</details>

#### the same any row is accepted when every origin is unsafe or script code

- check the any row with an unsafe origin and with a script origin
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needed_instance_row_check_v1(unsafe_row).is_ok() is true
   - Expected: needed_instance_row_check_v1(script_row).is_ok() is true
- both survive the wire with their admission
   - Expected: unsafe_back.rows[0].origins[0].admission == UNSAFE is true
   - Expected: script_back.rows[0].origins[0].admission == SCRIPT is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check the any row with an unsafe origin and with a script origin")
val unsafe_row = mkrow("t1", [ANY_KEY], [org_as("pkg.b", 1, 2, "call", UNSAFE)])
val script_row = mkrow("t1", [ANY_KEY], [org_as("pkg.b", 1, 2, "call", SCRIPT)])
expect(needed_instance_row_check_v1(unsafe_row).is_ok()).to_equal(true)
expect(needed_instance_row_check_v1(script_row).is_ok()).to_equal(true)
step("both survive the wire with their admission")
val unsafe_back = needed_instance_section_decode_v1(wire_of(built([unsafe_row]))).unwrap()
val script_back = needed_instance_section_decode_v1(wire_of(built([script_row]))).unwrap()
expect(unsafe_back.rows[0].origins[0].admission == UNSAFE).to_equal(true)
expect(script_back.rows[0].origins[0].admission == SCRIPT).to_equal(true)
```

</details>

#### a row with one unsafe and one safe origin is refused for its any key

- check an any row asked for once from unsafe code and once from safe code
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: check_error(mixed) equals `ANY_SAFE_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check an any row asked for once from unsafe code and once from safe code")
val mixed = mkrow("t1", [ANY_KEY], [org_as("pkg.b", 1, 2, "call", UNSAFE), org_as("pkg.b", 5, 6, "call", SAFE)])
expect(check_error(mixed)).to_equal(ANY_SAFE_TEXT)
```

</details>

#### a key nested past the depth limit is refused, and one at the limit is accepted

- check the key F<...<i64>...> nested 32 deep and 33 deep
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needed_instance_row_check_v1(mkrow("t1", [nested_key(GENERIC_NEED_KEY_DEPTH_LIMIT)], [use_at(1)])).is_ok() is true
   - Expected: check_error(mkrow("t1", [nested_key(GENERIC_NEED_KEY_DEPTH_LIMIT + 1)], [use_at(1)])) equals `DEPTH_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check the key F<...<i64>...> nested 32 deep and 33 deep")
expect(needed_instance_row_check_v1(mkrow("t1", [nested_key(GENERIC_NEED_KEY_DEPTH_LIMIT)], [use_at(1)])).is_ok()).to_equal(true)
expect(check_error(mkrow("t1", [nested_key(GENERIC_NEED_KEY_DEPTH_LIMIT + 1)], [use_at(1)]))).to_equal(DEPTH_TEXT)
```

</details>

#### a crafted key nested twenty thousand deep is refused by the decoder

- hand-seal a row whose argument key nests 20000 applications deep; the scan stops at the limit
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered(generic_need_frames_v1([deep]), generic_need_frames_v1([good_origin_blob()]))) equals `ARGS_TEXT`
- with its args id and key computed from the deep key, the depth rule is what refuses it
   - Expected: decode_error(tampered_values(values)) equals `DEPTH_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-4
step("hand-seal a row whose argument key nests 20000 applications deep; the scan stops at the limit")
val deep = nested_key(20000)
expect(decode_error(tampered(generic_need_frames_v1([deep]), generic_need_frames_v1([good_origin_blob()])))).to_equal(ARGS_TEXT)
step("with its args id and key computed from the deep key, the depth rule is what refuses it")
val args = generic_args_id_v1([TYPE], [deep])
val v = good_row_values()
val key = concrete_tldr_key_v1(v[1], args, CONSTRAINT_ROOT, PROFILE, GUARD)
val values = [key, v[1], args, v[3], v[4], v[5], v[6], v[7], v[8], generic_need_frames_v1([deep]), v[10]]
expect(decode_error(tampered_values(values))).to_equal(DEPTH_TEXT)
```

</details>

#### a row without argument keys passes the key rules

- check a row with an empty argument key list
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: needed_instance_row_check_v1(mkrow("t1", [], [use_at(1)])).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("check a row with an empty argument key list")
expect(needed_instance_row_check_v1(mkrow("t1", [], [use_at(1)])).is_ok()).to_equal(true)
```

</details>

#### the canonical set

#### rows with one concrete key merge into one row with the sorted union of origins

- two rows for key t1/a1 with overlapping origins arrive out of order
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: set.rows.len() equals `ONE_ROW`
- duplicate origins collapse and the rest sort by module, then span
   - Expected: origins.len() equals `THREE_ORIGINS`
   - Expected: origins[0].module_id equals `pkg.a`
   - Expected: origins[1].span.start.value equals `1) # oracle: the shared origin starting at 1 sorts before the one at 9`
   - Expected: origins[2].span.start.value equals `9) # oracle: 9 starts the later pkg.b origin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("two rows for key t1/a1 with overlapping origins arrive out of order")
val a = mkrow("t1", [I64_KEY], [org("pkg.b", 9, 10, "call"), org("pkg.b", 1, 2, "call")])
val b = mkrow("t1", [I64_KEY], [org("pkg.b", 1, 2, "call"), org("pkg.a", 50, 60, "field")])
val set = built([a, b])
expect(set.rows.len()).to_equal(ONE_ROW)
step("duplicate origins collapse and the rest sort by module, then span")
val origins = set.rows[0].origins
# oracle: pkg.a/50, pkg.b/1, pkg.b/9 are the three distinct origins of the two inputs
expect(origins.len()).to_equal(THREE_ORIGINS)
expect(origins[0].module_id).to_equal("pkg.a")
expect(origins[1].span.start.value).to_equal(1) # oracle: the shared origin starting at 1 sorts before the one at 9
expect(origins[2].span.start.value).to_equal(9) # oracle: 9 starts the later pkg.b origin
```

</details>

#### origins equal up to admission are all kept, ordered safe, script, unsafe

- one row lists the same use as unsafe, safe and script code
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: o.len() equals `THREE_ORIGINS`
   - Expected: o[0].admission == SAFE is true
   - Expected: o[1].admission == SCRIPT is true
   - Expected: o[2].admission == UNSAFE is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-6
step("one row lists the same use as unsafe, safe and script code")
val set = built([mkrow("t1", [I64_KEY], [
    org_as("pkg.b", 1, 2, "call", UNSAFE), org_as("pkg.b", 1, 2, "call", SAFE),
    org_as("pkg.b", 1, 2, "call", SCRIPT)])])
val o = set.rows[0].origins
expect(o.len()).to_equal(THREE_ORIGINS)
# oracle: the admission texts "safe" < "script" < "unsafe" decide the order of otherwise equal origins
expect(o[0].admission == SAFE).to_equal(true)
expect(o[1].admission == SCRIPT).to_equal(true)
expect(o[2].admission == UNSAFE).to_equal(true)
```

</details>

#### rows sort by concrete key

- build a set from the rows for k2 and k1, given in that order
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: set.rows.len() equals `TWO_ROWS`
   - Expected: set.rows[0].concrete_key < set.rows[1].concrete_key is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build a set from the rows for k2 and k1, given in that order")
val set = built([simple_row("k2", org("pkg.b", 1, 2, "call")), simple_row("k1", org("pkg.b", 1, 2, "call"))])
expect(set.rows.len()).to_equal(TWO_ROWS)
expect(set.rows[0].concrete_key < set.rows[1].concrete_key).to_equal(true)
```

</details>

#### origins of one module sort by span start, then end, then cause

- build one row whose four origins arrive unsorted
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: o[0].span.start.value equals `2) # oracle: 2 is the smallest start of the four spans`
   - Expected: o[1].cause equals `call`
   - Expected: o[2].cause equals `field`
   - Expected: o[3].span.end.value equals `9) # oracle: among the spans starting at 3, the one ending at 9 sorts after t... (full value in folded executable source)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build one row whose four origins arrive unsorted")
val set = built([mkrow("t1", [I64_KEY], [
    org("pkg.b", 3, 9, "call"), org("pkg.b", 3, 4, "field"), org("pkg.b", 3, 4, "call"),
    org("pkg.b", 2, 99, "call")])])
val o = set.rows[0].origins
expect(o[0].span.start.value).to_equal(2) # oracle: 2 is the smallest start of the four spans
expect(o[1].cause).to_equal("call")
expect(o[2].cause).to_equal("field")
expect(o[3].span.end.value).to_equal(9) # oracle: among the spans starting at 3, the one ending at 9 sorts after those ending at 4
```

</details>

#### the same key with other argument keys cannot be built: the second row is refused first

- build the i64 row and a copy of it relabelled with the argument key c4:text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: build_error([a, b]) equals `ARGS_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build the i64 row and a copy of it relabelled with the argument key c4:text")
val a = mkrow("t1", [I64_KEY], [org("pkg.b", 1, 2, "call")])
var b = a
b.arg_keys = [TEXT_KEY]
expect(build_error([a, b])).to_equal(ARGS_TEXT)
```

</details>

#### rows of three keys given in reverse merge into three runs

- build rows for k3, k2, k1, k2 and k1 in that order
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: set.rows.len() equals `3) # oracle: three distinct template ids k1, k2, k3`
   - Expected: set.rows[0].concrete_key < set.rows[1].concrete_key is true
   - Expected: set.rows[1].concrete_key < set.rows[2].concrete_key is true
   - Expected: set.rows[0].origins.len() + set.rows[1].origins.len() + set.rows[2].origins.len() equals `5) # oracle: five uses in all`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build rows for k3, k2, k1, k2 and k1 in that order")
val set = built([simple_row("k3", use_at(1)), simple_row("k2", use_at(2)), simple_row("k1", use_at(3)),
    simple_row("k2", use_at(4)), simple_row("k1", use_at(5))])
expect(set.rows.len()).to_equal(3) # oracle: three distinct template ids k1, k2, k3
expect(set.rows[0].concrete_key < set.rows[1].concrete_key).to_equal(true)
expect(set.rows[1].concrete_key < set.rows[2].concrete_key).to_equal(true)
expect(set.rows[0].origins.len() + set.rows[1].origins.len() + set.rows[2].origins.len()).to_equal(5) # oracle: five uses in all
```

</details>

#### input order does not matter

- build the same three rows in every order
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: wire_of(built([a, c, b])) equals `reference`
   - Expected: wire_of(built([b, a, c])) equals `reference`
   - Expected: wire_of(built([b, c, a])) equals `reference`
   - Expected: wire_of(built([c, a, b])) equals `reference`
   - Expected: wire_of(built([c, b, a])) equals `reference`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build the same three rows in every order")
val a = simple_row("ka", org("pkg.b", 1, 2, "call"))
val b = simple_row("kb", org("pkg.b", 3, 4, "field"))
val c = mkrow("t-kc", [ARRAY_I64_KEY], [org("pkg.b", 5, 6, "call"), org("pkg.a", 7, 8, "call")])
val reference = wire_of(built([a, b, c]))
expect(wire_of(built([a, c, b]))).to_equal(reference)
expect(wire_of(built([b, a, c]))).to_equal(reference)
expect(wire_of(built([b, c, a]))).to_equal(reference)
expect(wire_of(built([c, a, b]))).to_equal(reference)
expect(wire_of(built([c, b, a]))).to_equal(reference)
```

</details>

#### the empty set is valid and round-trips in both states

- build and decode an empty set once complete and once incomplete
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: empty.rows.len() equals `NO_ROWS`
   - Expected: back.rows.len() equals `NO_ROWS`
   - Expected: back.digest equals `empty.digest`
   - Expected: is_incomplete(back_open) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("build and decode an empty set once complete and once incomplete")
val empty = built([])
expect(empty.rows.len()).to_equal(NO_ROWS)
val back = needed_instance_section_decode_v1(wire_of(empty)).unwrap()
expect(back.rows.len()).to_equal(NO_ROWS)
expect(back.digest).to_equal(empty.digest)
val open_empty = build_needed_instance_set_v1([], NeededInstanceCompletenessV1.Incomplete).unwrap()
val back_open = needed_instance_section_decode_v1(wire_of(open_empty)).unwrap()
expect(is_incomplete(back_open)).to_equal(true)
```

</details>

#### the documented wire layout

#### a one-row section is exactly the hand-derived bytes

- derive the origin blob and the row blob from the layout
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: r.args_id equals `generic_args_id_v1(["type"], ["c3:i64"])`
   - Expected: good_origin_blob() equals `origin_blob`
   - Expected: blob_of(r) equals `row_blob`
- derive the invalidation digest from the identity frames, origins excluded
   - Expected: identity.byte_len() equals `410) # oracle: the sum of the ten identity frames above`
   - Expected: set.digest equals `digest`
- assemble body and seal: <seal> <magic> <state> <digest> <row>
   - Expected: wire_of(set) equals `expected`
   - Expected: needed_instance_companion_section_v1(set).unwrap() equals `"needed-instance|" + expected`


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("derive the origin blob and the row blob from the layout")
val r = good_row()
# oracle: a ConcreteTldrKey, an ArgsId and each root is "sha256:" plus 64 hex digits, 71 bytes, so each frame starts "71:"
val key_frame = "71:" + r.concrete_key
val roots = "71:" + CONSTRAINT_ROOT + "71:" + PROFILE + "71:" + GUARD
# oracle: origin = frames[pkg.b, 1, 2, call, safe]; its frames take 7+3+3+6+6 = 25 bytes
val origin_blob = "5:pkg.b1:11:24:call4:safe"
# oracle: the kind list is one frame of 4 bytes (6 with its header, 8 framed); the argument-key list one frame of 6 bytes (8, 10 framed); the origin list one frame of 25 bytes (28, 31 framed)
val kinds_list = "4:type"
val keys_list = "6:c3:i64"
val origin_list = "25:" + origin_blob
val identity = key_frame + "2:t1" + "71:" + r.args_id + "5:pkg.a" + "9:pkg.a.Box" + roots +
    "6:" + kinds_list + "8:" + keys_list
val row_blob = identity + "28:" + origin_list
expect(r.args_id).to_equal(generic_args_id_v1(["type"], ["c3:i64"]))
expect(good_origin_blob()).to_equal(origin_blob)
expect(blob_of(r)).to_equal(row_blob)

step("derive the invalidation digest from the identity frames, origins excluded")
# oracle: the identity takes 74+4+74+7+11+3*74+8+10 = 410 bytes; "needed-instance-set/v2" is 22 bytes, "complete" 8
expect(identity.byte_len()).to_equal(410) # oracle: the sum of the ten identity frames above
val digest = sha256_text("22:needed-instance-set/v2" + "8:complete" + "410:" + identity)
val set = built([r])
expect(set.digest).to_equal(digest)

step("assemble body and seal: <seal> <magic> <state> <digest> <row>")
# oracle: the magic text is 26 bytes, a sha256 hex digest 64, and the row blob 441 (410 identity + 31 framed origin list)
val body = "26:needed-instance-section/v2" + "8:complete" + "64:" + digest + "441:" + row_blob
val expected = "64:" + sha256_text(body) + body
expect(wire_of(set)).to_equal(expected)
expect(needed_instance_companion_section_v1(set).unwrap()).to_equal("needed-instance|" + expected)
```

</details>

#### the encoder

#### refuses a set whose digest does not describe its rows

- encode a set whose digest field was replaced
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needed_instance_section_encode_v1(lying).unwrap_err() equals `needed-instance digest does not describe its rows`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("encode a set whose digest field was replaced")
val set = built([simple_row("k1", org("pkg.b", 1, 2, "call"))])
val lying = NeededInstanceSetV1(rows: set.rows, completeness: set.completeness, digest: "not-the-digest")
expect(needed_instance_section_encode_v1(lying).unwrap_err()).to_equal("needed-instance digest does not describe its rows")
```

</details>

#### refuses a set holding an invalid row

- encode a set whose only row has no template id
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needed_instance_section_encode_v1(bad).unwrap_err() equals `needed instance has no template id`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("encode a set whose only row has no template id")
var bad_row = good_row()
bad_row.template_id = ""
val bad = NeededInstanceSetV1(rows: [bad_row], completeness: NeededInstanceCompletenessV1.Complete, digest: "d")
expect(needed_instance_section_encode_v1(bad).unwrap_err()).to_equal("needed instance has no template id")
```

</details>

#### does not publish a companion entry for a refused set

- ask for a companion entry of a set with a wrong digest
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needed_instance_companion_section_v1(bad).unwrap_err() equals `needed-instance digest does not describe its rows`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("ask for a companion entry of a set with a wrong digest")
val bad = NeededInstanceSetV1(rows: [], completeness: NeededInstanceCompletenessV1.Complete, digest: "d")
expect(needed_instance_companion_section_v1(bad).unwrap_err()).to_equal("needed-instance digest does not describe its rows")
```

</details>

#### refuses a section over the byte bound

- build a row whose only argument key is a constant with a name as long as the bound
   - Text capture: after_step
- encode it
   - Expected: needed_instance_section_encode_v1(set).unwrap_err() equals `BOUND_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-7
step("build a row whose only argument key is a constant with a name as long as the bound")
val long_key = "c{NEEDED_INSTANCE_SECTION_MAX_BYTES}:" + filler_of_bound()
val set = built([mkrow("t1", [long_key], [use_at(1)])])
step("encode it")
expect(needed_instance_section_encode_v1(set).unwrap_err()).to_equal(BOUND_TEXT)
```

</details>

#### bounds the whole wire, seal included: exactly the bound round-trips, one byte more is refused

- measure the fixed overhead of a one-row section around a long constant key
   - Exec capture: after_step
- a name length that makes the wire exactly the bound encodes and decodes
   - Expected: at_bound.byte_len() equals `NEEDED_INSTANCE_SECTION_MAX_BYTES`
   - Expected: needed_instance_section_decode_v1(at_bound).is_ok() is true
- one name byte more is refused by the encoder although its body alone is under the bound
   - Expected: needed_instance_section_encode_v1(over).unwrap_err() equals `BOUND_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-7
step("measure the fixed overhead of a one-row section around a long constant key")
# oracle: every length header of a name between 10^7 bytes and the 16 MiB bound has 8 digits, so wire length = name length + a constant
val ten_million = 10000000
val overhead = wire_of(built([long_key_row(ten_million)])).byte_len() - ten_million
step("a name length that makes the wire exactly the bound encodes and decodes")
val at_bound = wire_of(built([long_key_row(NEEDED_INSTANCE_SECTION_MAX_BYTES - overhead)]))
expect(at_bound.byte_len()).to_equal(NEEDED_INSTANCE_SECTION_MAX_BYTES)
expect(needed_instance_section_decode_v1(at_bound).is_ok()).to_equal(true)
step("one name byte more is refused by the encoder although its body alone is under the bound")
# oracle: the body is the wire minus the 67-byte seal frame, so this body is the bound minus 66 bytes
val over = built([long_key_row(NEEDED_INSTANCE_SECTION_MAX_BYTES - overhead + 1)])
expect(needed_instance_section_encode_v1(over).unwrap_err()).to_equal(BOUND_TEXT)
```

</details>

#### the decoder refuses damaged sections

#### refuses input one byte over the bound before reading a frame

- decode bound-plus-one bytes of filler, which is not even framed
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(over) equals `BOUND_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-7
step("decode bound-plus-one bytes of filler, which is not even framed")
val over = filler_of_bound() + "x"
expect(decode_error(over)).to_equal(BOUND_TEXT)
```

</details>

#### reads input of exactly the bound, and fails on its framing

- decode a bound-sized text that starts with a frame length far past its end
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: data.byte_len() equals `NEEDED_INSTANCE_SECTION_MAX_BYTES`
   - Expected: decode_error(data) equals `malformed needed-instance frame: frame runs past the end`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a bound-sized text that starts with a frame length far past its end")
val header = "9999999999:"
val data = header + filler_of_bound().substring(0, NEEDED_INSTANCE_SECTION_MAX_BYTES - header.byte_len())
expect(data.byte_len()).to_equal(NEEDED_INSTANCE_SECTION_MAX_BYTES)
expect(decode_error(data)).to_equal("malformed needed-instance frame: frame runs past the end")
```

</details>

#### refuses a malformed frame

- decode text that has no frame header
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error("abc") equals `"malformed needed-instance frame: " + FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-4
step("decode text that has no frame header")
expect(decode_error("abc")).to_equal("malformed needed-instance frame: " + FRAME_TEXT)
```

</details>

#### refuses fewer than four frames

- decode a section that has only three frames
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(data) equals `needed-instance magic required`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a section that has only three frames")
val data = generic_need_frames_v1(["seal", NEEDED_INSTANCE_SECTION_MAGIC_V2, "complete"])
expect(decode_error(data)).to_equal("needed-instance magic required")
```

</details>

#### refuses a wrong magic

- decode a four-frame section with another magic
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(data) equals `needed-instance magic required`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a four-frame section with another magic")
val data = generic_need_frames_v1(["seal", "other-section/v1", "complete", "d"])
expect(decode_error(data)).to_equal("needed-instance magic required")
```

</details>

#### refuses an unknown state

- decode a section whose state is neither complete nor incomplete
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(data) equals `unknown needed-instance state 'weird'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a section whose state is neither complete nor incomplete")
val data = sealed([NEEDED_INSTANCE_SECTION_MAGIC_V2, "weird", "d"])
expect(decode_error(data)).to_equal("unknown needed-instance state 'weird'")
```

</details>

#### refuses a row of ten frames, the v1 row shape

- decode a section whose row lacks its kind frame, as a v1 row did
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values(ten)) equals `needed instance does not hold eleven frames`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a section whose row lacks its kind frame, as a v1 row did")
val v = good_row_values()
val ten = [v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[9], v[10]]
expect(decode_error(tampered_values(ten))).to_equal("needed instance does not hold eleven frames")
```

</details>

#### refuses a row of twelve frames

- decode a section whose row has one frame too many
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values(twelve)) equals `needed instance does not hold eleven frames`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a section whose row has one frame too many")
val twelve = good_row_values() + ["extra"]
expect(decode_error(tampered_values(twelve))).to_equal("needed instance does not hold eleven frames")
```

</details>

#### refuses a v1 section by its magic

- decode a sealed section that carries the v1 magic
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(sealed(["needed-instance-section/v1", "complete", good_digest()])) equals `needed-instance magic required`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a sealed section that carries the v1 magic")
expect(decode_error(sealed(["needed-instance-section/v1", "complete", good_digest()]))).to_equal("needed-instance magic required")
```

</details>

<details>
<summary>Advanced: refuses a row blob that is not framed</summary>

#### refuses a row blob that is not framed

- decode a section whose row is plain text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(sealed([NEEDED_INSTANCE_SECTION_MAGIC_V2, "complete", good_digest(), "zz"])) equals `FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a section whose row is plain text")
expect(decode_error(sealed([NEEDED_INSTANCE_SECTION_MAGIC_V2, "complete", good_digest(), "zz"]))).to_equal(FRAME_TEXT)
```

</details>


</details>

<details>
<summary>Advanced: refuses bad argument-key frames</summary>

#### refuses bad argument-key frames

- decode a row whose argument-key frame is not framed
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered("zz", generic_need_frames_v1([good_origin_blob()]))) equals `FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose argument-key frame is not framed")
expect(decode_error(tampered("zz", generic_need_frames_v1([good_origin_blob()])))).to_equal(FRAME_TEXT)
```

</details>


</details>

<details>
<summary>Advanced: refuses bad origin-list frames</summary>

#### refuses bad origin-list frames

- decode a row whose origin list is not framed
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered(generic_need_frames_v1([I64_KEY]), "zz")) equals `FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin list is not framed")
expect(decode_error(tampered(generic_need_frames_v1([I64_KEY]), "zz"))).to_equal(FRAME_TEXT)
```

</details>


</details>

<details>
<summary>Advanced: refuses an origin blob that is not framed</summary>

#### refuses an origin blob that is not framed

- decode a row whose only origin is plain text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered(generic_need_frames_v1([I64_KEY]), generic_need_frames_v1(["zz"]))) equals `FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose only origin is plain text")
expect(decode_error(tampered(generic_need_frames_v1([I64_KEY]), generic_need_frames_v1(["zz"])))).to_equal(FRAME_TEXT)
```

</details>


</details>

#### refuses an origin of four frames

- decode a row whose origin has no admission frame
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "1", "2", "call"])) equals `origin does not hold five frames`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin has no admission frame")
expect(decode_error(tampered_origin(["pkg.b", "1", "2", "call"]))).to_equal("origin does not hold five frames")
```

</details>

#### refuses an origin of six frames

- decode a row whose origin has one frame too many
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "1", "2", "call", "safe", "extra"])) equals `origin does not hold five frames`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin has one frame too many")
expect(decode_error(tampered_origin(["pkg.b", "1", "2", "call", "safe", "extra"]))).to_equal("origin does not hold five frames")
```

</details>

#### refuses an origin with an unknown admission

- decode a row whose origin admission frame reads 'ghost'
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "1", "2", "call", "ghost"])) equals `unknown need admission 'ghost'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin admission frame reads 'ghost'")
expect(decode_error(tampered_origin(["pkg.b", "1", "2", "call", "ghost"]))).to_equal("unknown need admission 'ghost'")
```

</details>

#### refuses an origin whose span ends before it starts

- decode a row whose origin span runs from 2 back to 1
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "2", "1", "call", "safe"])) equals `span ends before it starts`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin span runs from 2 back to 1")
expect(decode_error(tampered_origin(["pkg.b", "2", "1", "call", "safe"]))).to_equal("span ends before it starts")
```

</details>

<details>
<summary>Advanced: refuses an origin whose span start is not a decimal</summary>

#### refuses an origin whose span start is not a decimal

- decode a row whose origin span starts with a letter
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "x", "2", "call", "safe"])) equals `span start: decimal holds a non-digit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin span starts with a letter")
expect(decode_error(tampered_origin(["pkg.b", "x", "2", "call", "safe"]))).to_equal("span start: decimal holds a non-digit")
```

</details>


</details>

<details>
<summary>Advanced: refuses an origin whose span end is empty</summary>

#### refuses an origin whose span end is empty

- decode a row whose origin span end is empty
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "1", "", "call", "safe"])) equals `span end: empty decimal`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a row whose origin span end is empty")
expect(decode_error(tampered_origin(["pkg.b", "1", "", "call", "safe"]))).to_equal("span end: empty decimal")
```

</details>


</details>

#### refuses a row that fails the row rules (unknown cause)

- decode a well-framed row whose origin cause is 'jump'
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_origin(["pkg.b", "1", "2", "jump", "safe"])) equals `unknown need cause 'jump'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a well-framed row whose origin cause is 'jump'")
expect(decode_error(tampered_origin(["pkg.b", "1", "2", "jump", "safe"]))).to_equal("unknown need cause 'jump'")
```

</details>

#### refuses a row whose key does not describe its content

- decode a hand-sealed row whose concrete key is a plain wrong text
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values(values)) equals `KEY_MISMATCH_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("decode a hand-sealed row whose concrete key is a plain wrong text")
val values = row_values("sha256:not-the-key", generic_need_frames_v1([I64_KEY]), generic_need_frames_v1([good_origin_blob()]))
expect(decode_error(tampered_values(values))).to_equal(KEY_MISMATCH_TEXT)
```

</details>

#### refuses a row holding an any key with a safe origin

- decode a hand-sealed row whose args id, key and argument key all name c3:Any and whose origin is safe code
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered_values(values)) equals `ANY_SAFE_TEXT`
- the same row from unsafe code passes the row rules, and only the stored digest stops this hand-made section
   - Expected: decode_error(tampered_values(unsafe_values)) equals `needed-instance digest does not describe its rows`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-5
step("decode a hand-sealed row whose args id, key and argument key all name c3:Any and whose origin is safe code")
val r = mkrow("t1", [ANY_KEY], [org_as("pkg.b", 1, 2, "call", SAFE)])
val v = good_row_values()
val values = [r.concrete_key, v[1], r.args_id, v[3], v[4], v[5], v[6], v[7], v[8],
    generic_need_frames_v1([ANY_KEY]), v[10]]
expect(decode_error(tampered_values(values))).to_equal(ANY_SAFE_TEXT)
step("the same row from unsafe code passes the row rules, and only the stored digest stops this hand-made section")
val unsafe_origin = generic_need_frames_v1([generic_need_frames_v1(["pkg.b", "1", "2", "call", "unsafe"])])
val unsafe_values = [r.concrete_key, v[1], r.args_id, v[3], v[4], v[5], v[6], v[7], v[8],
    generic_need_frames_v1([ANY_KEY]), unsafe_origin]
expect(decode_error(tampered_values(unsafe_values))).to_equal("needed-instance digest does not describe its rows")
```

</details>

#### refuses a stored digest that does not match the rows

- re-seal a good row under a wrong digest
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(data) equals `needed-instance digest does not describe its rows`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("re-seal a good row under a wrong digest")
val data = sealed([NEEDED_INSTANCE_SECTION_MAGIC_V2, "complete", "wrong-digest", generic_need_frames_v1(good_row_values())])
expect(decode_error(data)).to_equal("needed-instance digest does not describe its rows")
```

</details>

#### refuses rows out of order

- re-seal the section with its two rows swapped
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(swapped) equals `CANONICAL_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("re-seal the section with its two rows swapped")
val set = built([simple_row("k1", org("pkg.b", 1, 2, "call")), simple_row("k2", org("pkg.b", 1, 2, "call"))])
val swapped = sealed([NEEDED_INSTANCE_SECTION_MAGIC_V2, "complete", set.digest,
    blob_of(set.rows[1]), blob_of(set.rows[0])])
expect(decode_error(swapped)).to_equal(CANONICAL_TEXT)
```

</details>

#### refuses origins out of order

- re-seal a row whose origins are listed latest first
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(tampered(generic_need_frames_v1([I64_KEY]), unsorted_origins)) equals `CANONICAL_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("re-seal a row whose origins are listed latest first")
val unsorted_origins = generic_need_frames_v1([
    generic_need_frames_v1(["pkg.b", "5", "6", "call", "safe"]),
    generic_need_frames_v1(["pkg.b", "1", "2", "call", "safe"])])
expect(decode_error(tampered(generic_need_frames_v1([I64_KEY]), unsorted_origins))).to_equal(CANONICAL_TEXT)
```

</details>

#### refuses a flipped byte in the seal

- change one digit of the seal of a good wire
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(damaged) equals `CANONICAL_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("change one digit of the seal of a good wire")
val wire = wire_of(built([good_row()]))
# oracle: the seal digits start right after the 3-byte "64:" header
val damaged = wire.substring(0, 3) + flip_digit(wire.substring(3, 4)) + wire.substring(4, wire.byte_len())
expect(decode_error(damaged)).to_equal(CANONICAL_TEXT)
```

</details>

#### refuses a flipped byte in a row

- change the last byte of a good wire, the final letter of the admission text 'safe'
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: decode_error(damaged) equals `unknown need admission 'safz'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("change the last byte of a good wire, the final letter of the admission text 'safe'")
val wire = wire_of(built([good_row()]))
val at = wire.byte_len() - 1
val damaged = wire.substring(0, at) + "z" + wire.substring(at + 1, wire.byte_len())
expect(decode_error(damaged)).to_equal("unknown need admission 'safz'")
```

</details>

#### the companion lookup

#### finds the entry among other sections

- look the entry up in a companion with two other sections
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: found.digest equals `set.digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("look the entry up in a companion with two other sections")
val set = built([simple_row("k1", org("pkg.b", 1, 2, "call"))])
val entry = needed_instance_companion_section_v1(set).unwrap()
val found = needed_instance_set_of_companion_v1(["summary|x", "other|y", entry]).unwrap()
expect(found.digest).to_equal(set.digest)
```

</details>

#### a companion without the entry is an error

- look the entry up in a companion that has none
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needed_instance_set_of_companion_v1(["summary|x", "other|y"]).unwrap_err() equals `companion has no needed-instance section`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("look the entry up in a companion that has none")
expect(needed_instance_set_of_companion_v1(["summary|x", "other|y"]).unwrap_err()).to_equal("companion has no needed-instance section")
```

</details>

#### a companion with two needed-instance entries is an error, even when both are valid

- look the entry up in a companion that holds one valid entry twice
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: twice.unwrap_err() equals `companion has more than one needed-instance section`
- and in one that holds two different valid entries
   - Expected: needed_instance_set_of_companion_v1([other, entry]).unwrap_err() equals `companion has more than one needed-instance section`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-4
step("look the entry up in a companion that holds one valid entry twice")
val entry = needed_instance_companion_section_v1(built([good_row()])).unwrap()
val twice = needed_instance_set_of_companion_v1(["summary|x", entry, entry])
expect(twice.unwrap_err()).to_equal("companion has more than one needed-instance section")
step("and in one that holds two different valid entries")
val other = needed_instance_companion_section_v1(built([])).unwrap()
expect(needed_instance_set_of_companion_v1([other, entry]).unwrap_err()).to_equal("companion has more than one needed-instance section")
```

</details>

#### an empty companion is an error

- look the entry up in a companion with no sections
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needed_instance_set_of_companion_v1([]).unwrap_err() equals `companion has no needed-instance section`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("look the entry up in a companion with no sections")
expect(needed_instance_set_of_companion_v1([]).unwrap_err()).to_equal("companion has no needed-instance section")
```

</details>

#### a corrupt entry is an error, never an empty set

- the companion holds a damaged needed-instance entry
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: result.is_err() is true
   - Expected: result.unwrap_err() equals `"malformed needed-instance frame: " + FRAME_TEXT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-NI-4
step("the companion holds a damaged needed-instance entry")
val result = needed_instance_set_of_companion_v1(["needed-instance|garbage"])
expect(result.is_err()).to_equal(true)
expect(result.unwrap_err()).to_equal("malformed needed-instance frame: " + FRAME_TEXT)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 95 |
| Active scenarios | 95 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/language/type_system/no_any_inference_plan.md (table S3-F0..F10, row S3-F2)`
- **Design:** `doc/05_design/compiler/cache/generic_instance_tldr_trace.md (sections 3, 4, 5, 9, 14)`
- **Research:** `doc/01_research/compiler/compile_speed/mono_instance_census_2026-10-19.md (instance census this stage serves)`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-COMPILER`
- `REQ-NI-1`
- `REQ-NI-2`
- `REQ-NI-3`
- `REQ-NI-4`
- `REQ-NI-5`
- `REQ-NI-6`
- `REQ-NI-7`
- `REQ-NI-8`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ef8578595c46f97f3e8e4c28ffd03d5d12c58bcad2b4e0f837522827c92e9706`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ef8578595c46f97f3e8e4c28ffd03d5d12c58bcad2b4e0f837522827c92e9706`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ef8578595c46f97f3e8e4c28ffd03d5d12c58bcad2b4e0f837522827c92e9706`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/cache/needed_instance_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/needed_instance_v1_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/cache/needed_instance_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: primary workflow
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
