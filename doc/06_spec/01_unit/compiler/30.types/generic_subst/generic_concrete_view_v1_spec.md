# generic_concrete_view_v1_spec

> Purpose: pin the behaviour contract of the instance-request half of plan

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 85 | 85 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# generic_concrete_view_v1_spec

Purpose: pin the behaviour contract of the instance-request half of plan

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Plan | doc/03_plan/language/type_system/no_any_inference_plan.md (table S3-F0..F10, rows S3-F1 and S3-F2) |
| Design | doc/05_design/compiler/cache/generic_instance_tldr_trace.md (sections 3, 4, 5, 9, 14) |
| Research | doc/01_research/compiler/compile_speed/mono_instance_census_2026-10-19.md (instance census this stage serves) |
| Source | `test/01_unit/compiler/30.types/generic_subst/generic_concrete_view_v1_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: pin the behaviour contract of the instance-request half of plan
stage S3-F2. One generic use `Template<arg keys>` is answered by
`acquire_concrete_tldr_v1` with an immutable view in one of three states:
Concrete (every argument closed; the view carries its ConcreteTldrKey),
Partial (an argument still mentions a variable; IDE and hover only, no key)
or Unresolved (the request cannot be keyed; `error` names the rule). Two
consumers start from the same REQUEST and acquire the view themselves:
`produce_needed_instance_set_v1` turns a module's uses into the rows of its
`needed-instance|` section, and `generic_resolved_needs_v1` substitutes an
instance's arguments into its template's open needs without opening the body.

That no public function takes a view is the point: a Concrete view is made
only by acquisition, so a hand-built or edited view cannot become a row or a
resolved need. The scenarios that used to edit a view now send the same bad
input as a request and show that acquisition refuses it.

Audience: maintainers of the generic-instance path (the typed-HIR request
point, the instance task and replay of S3-F3) and reviewers of the rules
"never a key built on missing evidence" and "`any` only in unsafe or script
code".

Scope: the three closure states, the identity laws of the concrete key, every
Unresolved rule with its exact error text, the admission of `any` (request,
written need, resolved need, row origin), the instantiation depth limit, the
resolved needs and their refusals, and the producer: acceptance, replay data
of a row, diagnostics, completeness and refusals.

Assumptions: templates come from the real projector
(`project_generic_template_v2`, `project_generic_template_v1`), open needs from
`generic_template_fill_open_needs_v1`. Structural keys use the documented
encoding: `c<len>:<name>` constant, `v<len>:<binder>` variable,
`a<len>:<ctor>l<n>:<args>` application, lengths in UTF-8 bytes; binder ids are
`<module>.<Name>#<index>`. Substitution is the one model
`generic_subst_model` (plan S3-F0). Row shape and codec belong to
`needed_instance_v1`; this spec checks what the producer writes into them.

Limitations: evidence is Rust-seed interpreter runs only; no native or
self-hosted run exists for this module yet. The per-key node limit of design
section 5 belongs to plan S3-F3 and is not exercised here. A template entry is
still request data: a slot set without the fill's check is exercised by two
named scenarios.

Verification and troubleshooting: run this spec with the seed's `test`
command. A failing key-equality scenario means an input that should not be
identity (snapshot pin, binder spelling, open-needs slot) leaked into the
concrete key, or one that should be (constraint root, profile, guard root,
argument order) was dropped. A changed error text breaks the diagnostics that
quote it at the origin span.

**Research:** doc/01_research/compiler/compile_speed/mono_instance_census_2026-10-19.md (instance census this stage serves)
**Architecture:** doc/04_architecture/generic_rr_hir_variant_obj.md (generic template facets and instance objects)
**Plan:** doc/03_plan/language/type_system/no_any_inference_plan.md (table S3-F0..F10, rows S3-F1 and S3-F2)
**Design:** doc/05_design/compiler/cache/generic_instance_tldr_trace.md (sections 3, 4, 5, 9, 14)

| Requirement | Source sentence |
|---|---|
| REQ-CV-1 | S3-F2: concrete-view acquisition (`Concrete` only) |
| REQ-CV-2 | S3-F1: a binder rename changes neither (the decoded open needs nor the instance keys) |
| REQ-CV-3 | design 4: a request with an `Any` argument is admitted only in `unsafe` or script code; from safe code it is a diagnostic, never a row |
| REQ-CV-4 | design 5 and 9: argument nesting depth at most `GENERIC_INSTANTIATION_DEPTH_LIMIT`, a property of the key |
| REQ-CV-5 | design 9: `Partial` / `Unresolved` views are never codegen input; an `Unresolved` request is a diagnostic |
| REQ-CV-6 | design 3: substituting an instance's arguments into `open_needs` yields its concrete needs without opening the body |
| REQ-CV-7 | S3-F1: the open needs enter each instance's key, not any template fingerprint |
| REQ-CV-8 | S3-F2: module B using `Box<i64>` twice and `Box<text>` once writes two rows with three origins; a `Partial` view writes none and marks the set incomplete |
| REQ-CV-9 | design 5: a cache hit replays its stored rows, so a row carries what starting the instance task needs |
| REQ-CV-10 | review decision: a Concrete view is made only by acquisition; no public function takes a view |

## Scenarios

### concrete-view acquisition (plan S3-F2)

#### a request whose arguments are all closed gives a Concrete view

#### Box<i64> is Concrete and carries the template id, argument id and concrete key

- module B uses Box<i64>, where Box<T> has fields item: [T] and count: i64
- the view is Concrete with no error
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: view.error equals ``
- its three identities are the ones the cache contract computes
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: view.template_id equals `template_id`
   - Expected: view.args_id equals `args_id`
   - Expected: view.semantic_key equals `concrete_tldr_key_v1(template_id, args_id, NO_CONSTRAINTS,`
   - Expected: view.arg_keys equals `[I64_KEY]`
   - Expected: view.snapshot_pin equals `PIN`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-1 REQ-SSPEC-COMPILER
step("module B uses Box<i64>, where Box<T> has fields item: [T] and count: i64")
val entry = box_template()
val view = acquire(entry, [I64_KEY])

step("the view is Concrete with no error")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(view.error).to_equal("")

step("its three identities are the ones the cache contract computes")
val template_id = generic_template_id_v2(entry)
val args_id = generic_args_id_v1([GENERIC_PARAM_KIND_TYPE], [I64_KEY])
expect(view.template_id).to_equal(template_id)
expect(view.args_id).to_equal(args_id)
expect(view.semantic_key).to_equal(concrete_tldr_key_v1(template_id, args_id, NO_CONSTRAINTS,
    PROFILE, entry.active_guard_root))
expect(view.arg_keys).to_equal([I64_KEY])
expect(view.snapshot_pin).to_equal(PIN)
```

</details>

#### the generic field reads Array<i64> and the plain field reads its template key

- acquire Box<i64>
- read both fields through the ordinary typed-AST accessor
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_I64_KEY`
   - Expected: concrete_tldr_field_type_key(view, COUNT_FIELD) equals `I64_KEY`
- only the generic field is overridden
   - Expected: view.overrides.len() equals `ONE_OVERRIDE`
   - Expected: view.overrides[0].field_index equals `ITEM_FIELD`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box<i64>")
val view = acquire(box_template(), [I64_KEY])
step("read both fields through the ordinary typed-AST accessor")
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_I64_KEY)
expect(concrete_tldr_field_type_key(view, COUNT_FIELD)).to_equal(I64_KEY)
step("only the generic field is overridden")
expect(view.overrides.len()).to_equal(ONE_OVERRIDE)
expect(view.overrides[0].field_index).to_equal(ITEM_FIELD)
```

</details>

#### a v1-schema template is keyed by its v1 template id

- the same Box<T> declaration goes through the v1 projector
- the view is Concrete and names the v1 template id
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: view.template_id equals `generic_template_id_v1(entry)`
   - Expected: view.template_id == "" is false
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_I64_KEY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("the same Box<T> declaration goes through the v1 projector")
val entry = project_generic_template_v1(box_decl("T")).unwrap()
val view = acquire(entry, [I64_KEY])
step("the view is Concrete and names the v1 template id")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(view.template_id).to_equal(generic_template_id_v1(entry))
expect(view.template_id == "").to_equal(false)
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_I64_KEY)
```

</details>

#### identity laws of the concrete key

#### the same request twice gives the same key

- acquire Box<i64> twice from the same template
- both views carry one concrete key
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: second.semantic_key equals `first.semantic_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box<i64> twice from the same template")
val first = acquire(box_template(), [I64_KEY])
val second = acquire(box_template(), [I64_KEY])
step("both views carry one concrete key")
expect(second.semantic_key).to_equal(first.semantic_key)
```

</details>

#### Box<i64> and Box<text> are different instances

- acquire Box<i64> and Box<text>
- both are Concrete and their keys differ
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: vt.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: vi.semantic_key == vt.semantic_key is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box<i64> and Box<text>")
val vi = acquire(box_template(), [I64_KEY])
val vt = acquire(box_template(), [TEXT_KEY])
step("both are Concrete and their keys differ")
expect(vt.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(vi.semantic_key == vt.semantic_key).to_equal(false)
```

</details>

#### argument order is part of the key: Pair<i64, text> is not Pair<text, i64>

- acquire Pair<i64, text> and Pair<text, i64>
- both are Concrete, their keys differ and the first field follows the first argument
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: forward.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: backward.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: forward.semantic_key == backward.semantic_key is false
   - Expected: concrete_tldr_field_type_key(forward, 0) equals `I64_KEY`
   - Expected: concrete_tldr_field_type_key(backward, 0) equals `TEXT_KEY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Pair<i64, text> and Pair<text, i64>")
val forward = acquire(pair_template(), [I64_KEY, TEXT_KEY])
val backward = acquire(pair_template(), [TEXT_KEY, I64_KEY])
step("both are Concrete, their keys differ and the first field follows the first argument")
expect(forward.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(backward.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(forward.semantic_key == backward.semantic_key).to_equal(false)
expect(concrete_tldr_field_type_key(forward, 0)).to_equal(I64_KEY)
expect(concrete_tldr_field_type_key(backward, 0)).to_equal(TEXT_KEY)
```

</details>

#### the constraint root, the profile digest and the active guard root each move the key

- a different constraint root
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: acquire_concrete_tldr_v1(constrained).semantic_key == base.semantic_key is false
- a different profile digest
   - Expected: acquire_concrete_tldr_v1(profiled).semantic_key == base.semantic_key is false
- the template projected under another active guard root
   - Expected: guarded.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: guarded.semantic_key == base.semantic_key is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val base = acquire(box_template(), [I64_KEY])
step("a different constraint root")
var constrained = request(box_template(), [I64_KEY])
constrained.constraint_root = CONSTRAINT_ROOT
expect(acquire_concrete_tldr_v1(constrained).semantic_key == base.semantic_key).to_equal(false)
step("a different profile digest")
var profiled = request(box_template(), [I64_KEY])
profiled.profile_digest = guard("profile-b")
expect(acquire_concrete_tldr_v1(profiled).semantic_key == base.semantic_key).to_equal(false)
step("the template projected under another active guard root")
var other = box_decl("T")
other.active_guard_root = guard("other-test-profile")
val guarded = acquire(project_generic_template_v2(other).unwrap(), [I64_KEY])
expect(guarded.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(guarded.semantic_key == base.semantic_key).to_equal(false)
```

</details>

#### the snapshot pin is carried by the view but does not move the key

- acquire Box<i64> at a later snapshot pin
- the view records the new pin and keeps the key of the earlier pin
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: view.snapshot_pin equals `g2`
   - Expected: view.semantic_key equals `acquire(box_template(), [I64_KEY]).semantic_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box<i64> at a later snapshot pin")
var later = request(box_template(), [I64_KEY])
later.snapshot_pin = "g2"
val view = acquire_concrete_tldr_v1(later)
step("the view records the new pin and keeps the key of the earlier pin")
expect(view.snapshot_pin).to_equal("g2")
expect(view.semantic_key).to_equal(acquire(box_template(), [I64_KEY]).semantic_key)
```

</details>

#### renaming the binder T to U keeps the key and the field keys

- project Box<U> with field item: [U] and acquire it at i64
- the key and the field key equal those of Box<T>
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: renamed.semantic_key equals `original.semantic_key`
   - Expected: concrete_tldr_field_type_key(renamed, ITEM_FIELD) equals `concrete_tldr_field_type_key(original, ITEM_FIELD)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-2
step("project Box<U> with field item: [U] and acquire it at i64")
val renamed = acquire(project_generic_template_v2(box_decl("U")).unwrap(), [I64_KEY])
val original = acquire(box_template(), [I64_KEY])
step("the key and the field key equal those of Box<T>")
expect(renamed.semantic_key).to_equal(original.semantic_key)
expect(concrete_tldr_field_type_key(renamed, ITEM_FIELD)).to_equal(concrete_tldr_field_type_key(original, ITEM_FIELD))
```

</details>

#### filling the open-needs slot does not move the view key

- acquire Box<i64> from the template before and after its open needs are filled
- the open needs are no template fingerprint, so key and template id agree
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: with_needs.semantic_key equals `absent.semantic_key`
   - Expected: with_needs.template_id equals `absent.template_id`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-7
step("acquire Box<i64> from the template before and after its open needs are filled")
val absent = acquire(box_template(), [I64_KEY])
val with_needs = acquire(box_with_needs(), [I64_KEY])
step("the open needs are no template fingerprint, so key and template id agree")
expect(with_needs.semantic_key).to_equal(absent.semantic_key)
expect(with_needs.template_id).to_equal(absent.template_id)
```

</details>

#### an argument that still mentions a variable gives a Partial view

#### Box<U> is Partial, has no error, and its field keeps the variable

- acquire Box<U> where U is a variable of the using scope
- the view is Partial and its field still mentions U
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_PARTIAL`
   - Expected: view.error equals ``
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_PREFIX + OPEN_U_KEY`
- a Partial view is IDE-only, so it carries no concrete key and no argument id
   - Expected: view.semantic_key equals ``
   - Expected: view.args_id equals ``
   - Expected: view.template_id equals `generic_template_id_v2(box_template())`
   - Expected: view.arg_keys equals `[OPEN_U_KEY]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-5
step("acquire Box<U> where U is a variable of the using scope")
val view = acquire(box_template(), [OPEN_U_KEY])
step("the view is Partial and its field still mentions U")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_PARTIAL)
expect(view.error).to_equal("")
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_PREFIX + OPEN_U_KEY)
step("a Partial view is IDE-only, so it carries no concrete key and no argument id")
expect(view.semantic_key).to_equal("")
expect(view.args_id).to_equal("")
expect(view.template_id).to_equal(generic_template_id_v2(box_template()))
expect(view.arg_keys).to_equal([OPEN_U_KEY])
```

</details>

#### Box<[U]> is Partial too: a variable nested inside an application counts

- acquire Box<[U]>
- the view is Partial and the field nests the variable twice
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_PARTIAL`
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_PREFIX + ARRAY_PREFIX + OPEN_U_KEY`
   - Expected: view.semantic_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box<[U]>")
val view = acquire(box_template(), [ARRAY_PREFIX + OPEN_U_KEY])
step("the view is Partial and the field nests the variable twice")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_PARTIAL)
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_PREFIX + ARRAY_PREFIX + OPEN_U_KEY)
expect(view.semantic_key).to_equal("")
```

</details>

#### a field that mentions a foreign variable is still Partial when an argument is open

- Box<U> from a template whose item field was edited to [X], X not a binder
- the view is Partial; its field keeps X
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_PARTIAL`
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_PREFIX + FOREIGN_X_KEY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<U> from a template whose item field was edited to [X], X not a binder")
val foreign = with_field_type_key(box_template(), ITEM_FIELD, ARRAY_PREFIX + FOREIGN_X_KEY)
val view = acquire(foreign, [OPEN_U_KEY])
step("the view is Partial; its field keeps X")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_PARTIAL)
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_PREFIX + FOREIGN_X_KEY)
```

</details>

#### the template's `generic` field flag is not trusted

#### a field marked non-generic is still instantiated, so Box<i64> reads Array<i64>

- take Box<T> and clear the generic flag of its item field
- the flag is outside the template identity
   - Expected: generic_template_id_v2(entry) equals `generic_template_id_v2(box_template())`
- acquire Box<i64>: the view is Concrete and the binder is substituted
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_I64_KEY`
   - Expected: view.overrides.len() equals `ONE_OVERRIDE`
   - Expected: view.semantic_key equals `acquire(box_template(), [I64_KEY]).semantic_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("take Box<T> and clear the generic flag of its item field")
var entry = box_template()
var fields = entry.fields
var item = fields[ITEM_FIELD]
item.generic = false
fields[ITEM_FIELD] = item
entry.fields = fields
step("the flag is outside the template identity")
expect(generic_template_id_v2(entry)).to_equal(generic_template_id_v2(box_template()))
step("acquire Box<i64>: the view is Concrete and the binder is substituted")
val view = acquire(entry, [I64_KEY])
expect(view.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_I64_KEY)
expect(view.overrides.len()).to_equal(ONE_OVERRIDE)
expect(view.semantic_key).to_equal(acquire(box_template(), [I64_KEY]).semantic_key)
```

</details>

#### rule: a field may not stay open under closed arguments

#### a field that mentions a variable no argument binds makes the request Unresolved

- Box<i64> from a template whose item field was edited to [X], X not a binder
- no Concrete view, and no key, is built over the open field
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `field item stays open under closed arguments`
   - Expected: view.semantic_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<i64> from a template whose item field was edited to [X], X not a binder")
val foreign = with_field_type_key(box_template(), ITEM_FIELD, ARRAY_PREFIX + FOREIGN_X_KEY)
val view = acquire(foreign, [I64_KEY])
step("no Concrete view, and no key, is built over the open field")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("field item stays open under closed arguments")
expect(view.semantic_key).to_equal("")
```

</details>

#### an Unresolved view carries no identity

#### it has no concrete key, no argument id and no overrides, but keeps the request's arguments

- acquire Box with two arguments although it takes one
- the view is Unresolved and has nothing a codegen input could key on
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.semantic_key equals ``
   - Expected: view.args_id equals ``
   - Expected: view.overrides.len() equals `NO_OVERRIDES`
- it still reports what was asked, for the diagnostic at the origin span
   - Expected: view.arg_keys equals `[I64_KEY, TEXT_KEY]`
   - Expected: view.snapshot_pin equals `PIN`
   - Expected: view.template_id equals `generic_template_id_v2(box_template())`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-5
step("acquire Box with two arguments although it takes one")
val view = acquire(box_template(), [I64_KEY, TEXT_KEY])
step("the view is Unresolved and has nothing a codegen input could key on")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.semantic_key).to_equal("")
expect(view.args_id).to_equal("")
expect(view.overrides.len()).to_equal(NO_OVERRIDES)
step("it still reports what was asked, for the diagnostic at the origin span")
expect(view.arg_keys).to_equal([I64_KEY, TEXT_KEY])
expect(view.snapshot_pin).to_equal(PIN)
expect(view.template_id).to_equal(generic_template_id_v2(box_template()))
```

</details>

#### rule: the template must have an identity

#### an invalid v2 entry (unknown declaration kind) is refused with no template id

- take a projected Box entry and set an unknown declaration kind
- the request is refused before anything is keyed
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `template has no identity`
   - Expected: view.template_id equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("take a projected Box entry and set an unknown declaration kind")
var entry = box_template()
entry.declaration_kind = "enum"
val view = acquire(entry, [I64_KEY])
step("the request is refused before anything is keyed")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("template has no identity")
expect(view.template_id).to_equal("")
```

</details>

<details>
<summary>Advanced: without an identity there is nothing to count parameters against, so arity is not reported</summary>

#### without an identity there is nothing to count parameters against, so arity is not reported

- the same invalid entry is asked with two arguments
- the identity rule is the one reported
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(entry, [I64_KEY, TEXT_KEY]).error equals `template has no identity`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("the same invalid entry is asked with two arguments")
var entry = box_template()
entry.declaration_kind = "enum"
step("the identity rule is the one reported")
expect(acquire(entry, [I64_KEY, TEXT_KEY]).error).to_equal("template has no identity")
```

</details>


</details>

#### rule: the requested template module must own the template symbol

#### module pkg owns pkg.Box and the request is Concrete

- Box<i64> requested with template module pkg for symbol pkg.Box
- pkg followed by a dot starts the symbol, so the request is keyed
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: view.closure_status equals `GENERIC_CLOSURE_CONCRETE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<i64> requested with template module pkg for symbol pkg.Box")
val view = acquire_concrete_tldr_v1(request_in(box_template(), [I64_KEY], "pkg"))
step("pkg followed by a dot starts the symbol, so the request is keyed")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
```

</details>

#### another module, a text-only prefix and an empty module are refused

- module other for pkg.Box
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire_concrete_tldr_v1(request_in(box_template(), [I64_KEY], "other")).error equals `OWNER_ERROR`
- module pk, a text prefix of pkg.Box but not a dotted prefix
   - Expected: acquire_concrete_tldr_v1(request_in(box_template(), [I64_KEY], "pk")).error equals `OWNER_ERROR`
- an empty module
   - Expected: empty_module.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: empty_module.error equals `OWNER_ERROR`
   - Expected: empty_module.template_id equals `generic_template_id_v2(box_template())`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module other for pkg.Box")
expect(acquire_concrete_tldr_v1(request_in(box_template(), [I64_KEY], "other")).error).to_equal(OWNER_ERROR)
step("module pk, a text prefix of pkg.Box but not a dotted prefix")
expect(acquire_concrete_tldr_v1(request_in(box_template(), [I64_KEY], "pk")).error).to_equal(OWNER_ERROR)
step("an empty module")
val empty_module = acquire_concrete_tldr_v1(request_in(box_template(), [I64_KEY], ""))
expect(empty_module.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(empty_module.error).to_equal(OWNER_ERROR)
expect(empty_module.template_id).to_equal(generic_template_id_v2(box_template()))
```

</details>

#### only the declaring module owns a symbol: pkg.sub owns pkg.sub.Box, its ancestor pkg does not

- Box<T> declared in module pkg.sub, so its symbol is pkg.sub.Box
   - Expected: sub.symbol_id equals `pkg.sub.Box`
- requested with template module pkg.sub
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: acquire_concrete_tldr_v1(request_in(sub, [I64_KEY], "pkg.sub")).closure_status equals `GENERIC_CLOSURE_CONCRETE`
- requested with the ancestor module pkg
   - Expected: acquire_concrete_tldr_v1(request_in(sub, [I64_KEY], "pkg")).error equals `OWNER_ERROR`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> declared in module pkg.sub, so its symbol is pkg.sub.Box")
val sub = sub_box_template()
expect(sub.symbol_id).to_equal("pkg.sub.Box")
step("requested with template module pkg.sub")
expect(acquire_concrete_tldr_v1(request_in(sub, [I64_KEY], "pkg.sub")).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
step("requested with the ancestor module pkg")
expect(acquire_concrete_tldr_v1(request_in(sub, [I64_KEY], "pkg")).error).to_equal(OWNER_ERROR)
```

</details>

#### the empty module owns nothing, not even the degenerate symbol .Box

- Box<T> projected with an empty module path, so its symbol is .Box
   - Expected: loose.symbol_id equals `.Box`
- acquired with an empty template module
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: acquire_concrete_tldr_v1(r).error equals `OWNER_ERROR`
- through the producer it is one diagnostic and the set is still built
   - Expected: production.set.rows.len() equals `NO_ROWS`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `OWNER_ERROR`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> projected with an empty module path, so its symbol is .Box")
val loose = loose_box_template()
expect(loose.symbol_id).to_equal(".Box")
step("acquired with an empty template module")
val r = request_in(loose, [I64_KEY], "")
expect(acquire_concrete_tldr_v1(r).error).to_equal(OWNER_ERROR)
step("through the producer it is one diagnostic and the set is still built")
val production = produce([use_in_b(r, FIRST_I64_USE_AT)])
expect(production.set.rows.len()).to_equal(NO_ROWS)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal(OWNER_ERROR)
```

</details>

<details>
<summary>Advanced: limitation: a declaration name holding a dot is not acquirable under its real module</summary>

#### limitation: a declaration name holding a dot is not acquirable under its real module

- Box.Inner<T> declared in module pkg, so its symbol is pkg.Box.Inner
   - Expected: dotted.symbol_id equals `pkg.Box.Inner`
- the entry does not record its module, so pkg.Box.Inner reads as module pkg.Box; under pkg it is refused
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire_concrete_tldr_v1(request_in(dotted, [I64_KEY], "pkg")).error equals `OWNER_ERROR`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box.Inner<T> declared in module pkg, so its symbol is pkg.Box.Inner")
val dotted = dotted_name_template()
expect(dotted.symbol_id).to_equal("pkg.Box.Inner")
step("the entry does not record its module, so pkg.Box.Inner reads as module pkg.Box; under pkg it is refused")
expect(acquire_concrete_tldr_v1(request_in(dotted, [I64_KEY], "pkg")).error).to_equal(OWNER_ERROR)
```

</details>


</details>

<details>
<summary>Advanced: the ownership rule sits after the identity rule and before the guard-root rule</summary>

#### the ownership rule sits after the identity rule and before the guard-root rule

- an entry without identity named from module other
- the identity rule is reported
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire_concrete_tldr_v1(request_in(no_identity, [I64_KEY], "other")).error equals `template has no identity`
- a v1 entry with no guard root named from module other
   - Expected: acquire_concrete_tldr_v1(request_in(v1_box_with_guard(""), [I64_KEY], "other")).error equals `OWNER_ERROR`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("an entry without identity named from module other")
var no_identity = box_template()
no_identity.declaration_kind = "enum"
step("the identity rule is reported")
expect(acquire_concrete_tldr_v1(request_in(no_identity, [I64_KEY], "other")).error).to_equal("template has no identity")
step("a v1 entry with no guard root named from module other")
expect(acquire_concrete_tldr_v1(request_in(v1_box_with_guard(""), [I64_KEY], "other")).error).to_equal(OWNER_ERROR)
```

</details>


</details>

#### rule: the template must have an admissible active guard root

#### a v1 entry with an empty guard root is refused but keeps its template id

- project Box<T> through the v1 projector with no active guard root
- the request is refused and names the template it could not key
   - Text capture: after_step
   - Evidence: text output verified by 4 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `template has no admissible active guard root`
   - Expected: view.template_id equals `generic_template_id_v1(entry)`
   - Expected: view.template_id == "" is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("project Box<T> through the v1 projector with no active guard root")
val entry = v1_box_with_guard("")
val view = acquire(entry, [I64_KEY])
step("the request is refused and names the template it could not key")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("template has no admissible active guard root")
expect(view.template_id).to_equal(generic_template_id_v1(entry))
expect(view.template_id == "").to_equal(false)
```

</details>

#### a v1 entry whose guard root is not an algorithm-tagged digest is refused

- project Box<T> through the v1 projector with guard root text that is no digest
- the request is refused, so no key folds the bogus root
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `template has no admissible active guard root`
   - Expected: view.semantic_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("project Box<T> through the v1 projector with guard root text that is no digest")
val entry = v1_box_with_guard("not-a-digest")
val view = acquire(entry, [I64_KEY])
step("the request is refused, so no key folds the bogus root")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("template has no admissible active guard root")
expect(view.semantic_key).to_equal("")
```

</details>

#### a v1 entry whose guard root is a crc32 digest is refused

- project Box<T> through the v1 projector with guard root crc32:deadbeef
- crc32 is not collision resistant, so it cannot be part of a key
   - Text capture: after_step
   - Evidence: text output verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `template has no admissible active guard root`
   - Expected: view.semantic_key equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("project Box<T> through the v1 projector with guard root crc32:deadbeef")
val view = acquire(v1_box_with_guard("crc32:deadbeef"), [I64_KEY])
step("crc32 is not collision resistant, so it cannot be part of a key")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("template has no admissible active guard root")
expect(view.semantic_key).to_equal("")
```

</details>

#### rule: the number of arguments must match the parameters

#### too few arguments for Pair<A, B> are refused

- acquire Pair with one argument
- the error names both counts
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(pair_template(), [I64_KEY]).error equals `arity mismatch: 2 parameter(s), 1 argument(s)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Pair with one argument")
step("the error names both counts")
expect(acquire(pair_template(), [I64_KEY]).error).to_equal("arity mismatch: 2 parameter(s), 1 argument(s)")
```

</details>

#### too many arguments for Box<T> are refused

- acquire Box with two arguments
- the error names both counts
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(box_template(), [I64_KEY, TEXT_KEY]).error equals `arity mismatch: 1 parameter(s), 2 argument(s)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box with two arguments")
step("the error names both counts")
expect(acquire(box_template(), [I64_KEY, TEXT_KEY]).error).to_equal("arity mismatch: 1 parameter(s), 2 argument(s)")
```

</details>

#### rule: every parameter kind must be type or const

#### a v1 entry with an unknown parameter kind is refused at acquisition

- project Box<T> through the v1 projector and give its parameter the kind lifetime
- the request is refused and names the kind and position
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `unknown parameter kind 'lifetime' at position 0`
- the same entry with kind type is Concrete
   - Expected: acquire(v1_box_with_kind(GENERIC_PARAM_KIND_TYPE), [I64_KEY]).closure_status equals `GENERIC_CLOSURE_CONCRETE`
- and with kind const it passes the kind check
   - Expected: acquire(v1_box_with_kind(GENERIC_PARAM_KIND_CONST), [I64_KEY]).closure_status equals `GENERIC_CLOSURE_CONCRETE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("project Box<T> through the v1 projector and give its parameter the kind lifetime")
val view = acquire(v1_box_with_kind("lifetime"), [I64_KEY])
step("the request is refused and names the kind and position")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("unknown parameter kind 'lifetime' at position 0")
step("the same entry with kind type is Concrete")
expect(acquire(v1_box_with_kind(GENERIC_PARAM_KIND_TYPE), [I64_KEY]).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
step("and with kind const it passes the kind check")
expect(acquire(v1_box_with_kind(GENERIC_PARAM_KIND_CONST), [I64_KEY]).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
```

</details>

#### an unknown kind is one diagnostic, and the good use still becomes a row

- module B uses the bad v1 Box<i64> and the good Box<i64>
- one row, Incomplete, one diagnostic naming the kind
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `unknown parameter kind 'lifetime' at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses the bad v1 Box<i64> and the good Box<i64>")
val production = produce([
    use_in_b(request(v1_box_with_kind("lifetime"), [I64_KEY]), TEXT_USE_AT),
    use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT)])
step("one row, Incomplete, one diagnostic naming the kind")
expect(production.set.rows.len()).to_equal(ONE_ROW)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal("unknown parameter kind 'lifetime' at position 0")
```

</details>

#### rule: every argument key must be canonical (a non-canonical key is malformed)

#### a zero-padded length or count is refused, so one type has one key

- Box<c03:i64>: the name length 3 written as 03
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(box_template(), [PADDED_LENGTH_KEY]).error equals `malformed argument key at position 0`
- Box<a5:Arrayl01:c3:i64>: the argument count 1 written as 01
   - Expected: acquire(box_template(), [PADDED_COUNT_KEY]).error equals `malformed argument key at position 0`
- the canonical spelling c3:i64 is Concrete
   - Expected: acquire(box_template(), [I64_KEY]).closure_status equals `GENERIC_CLOSURE_CONCRETE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<c03:i64>: the name length 3 written as 03")
expect(acquire(box_template(), [PADDED_LENGTH_KEY]).error).to_equal("malformed argument key at position 0")
step("Box<a5:Arrayl01:c3:i64>: the argument count 1 written as 01")
expect(acquire(box_template(), [PADDED_COUNT_KEY]).error).to_equal("malformed argument key at position 0")
step("the canonical spelling c3:i64 is Concrete")
expect(acquire(box_template(), [I64_KEY]).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
```

</details>

#### the producer reports a padded key as one diagnostic and keeps the other rows

- module B uses Box<c3:i64> at 10 and Box<c03:i64> at 20
- one row, Incomplete, one diagnostic at offset 20
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `malformed argument key at position 0`
   - Expected: production.diagnostics[0].origin.span.start.value equals `TEXT_USE_AT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses Box<c3:i64> at 10 and Box<c03:i64> at 20")
val production = produce([
    use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT),
    use_in_b(request(box_template(), [PADDED_LENGTH_KEY]), TEXT_USE_AT)])
step("one row, Incomplete, one diagnostic at offset 20")
expect(production.set.rows.len()).to_equal(ONE_ROW)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal("malformed argument key at position 0")
expect(production.diagnostics[0].origin.span.start.value).to_equal(TEXT_USE_AT)
```

</details>

#### rule: every argument key must be well formed

<details>
<summary>Advanced: an empty key, a length past the end, trailing text and an unknown tag are refused</summary>

#### an empty key, a length past the end, trailing text and an unknown tag are refused

- an empty key
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(box_template(), [""]).error equals `malformed argument key at position 0`
- a name length that runs past the end of the key
   - Expected: acquire(box_template(), ["c9:i64"]).error equals `malformed argument key at position 0`
- trailing text after a complete key
   - Expected: acquire(box_template(), ["c3:i64x"]).error equals `malformed argument key at position 0`
- a tag that is not c, v or a
   - Expected: acquire(box_template(), ["x3:i64"]).error equals `malformed argument key at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("an empty key")
expect(acquire(box_template(), [""]).error).to_equal("malformed argument key at position 0")
step("a name length that runs past the end of the key")
expect(acquire(box_template(), ["c9:i64"]).error).to_equal("malformed argument key at position 0")
step("trailing text after a complete key")
expect(acquire(box_template(), ["c3:i64x"]).error).to_equal("malformed argument key at position 0")
step("a tag that is not c, v or a")
expect(acquire(box_template(), ["x3:i64"]).error).to_equal("malformed argument key at position 0")
```

</details>


</details>

#### the error names the position of the bad argument

- Pair<i64, X> where X claims two Array arguments but holds one
- the second position is reported
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `malformed argument key at position 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pair<i64, X> where X claims two Array arguments but holds one")
val view = acquire(pair_template(), [I64_KEY, "a5:Arrayl2:c3:i64"])
step("the second position is reported")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("malformed argument key at position 1")
```

</details>

#### a byte-framed key with a non-ASCII name is acquired like any other

- the v2 projector writes the closed key of `箱.Item`, framed by UTF-8 bytes
   - Expected: key equals `a14:Named:箱.Iteml0:`
- used as the argument of Box<T>, whose item field is [T]
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: concrete_tldr_field_type_key(view, 0) equals `"a5:Arrayl1:" + key`
- the template declared in module 箱 is acquirable when the request names that module
   - Expected: own.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: concrete_tldr_field_type_key(own, 0) equals `key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("the v2 projector writes the closed key of `箱.Item`, framed by UTF-8 bytes")
val holder = project_generic_template_v2(decl("箱", "Holder", ["T"], [field("item", "Item")])).unwrap()
val key = holder.fields[0].type_key
# oracle: "Named:" (6 bytes) + "箱" (3 bytes) + ".Item" (5 bytes) = 14 bytes.
expect(key).to_equal("a14:Named:箱.Iteml0:")
step("used as the argument of Box<T>, whose item field is [T]")
val view = acquire(box_template(), [key])
expect(view.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(concrete_tldr_field_type_key(view, 0)).to_equal("a5:Arrayl1:" + key)
step("the template declared in module 箱 is acquirable when the request names that module")
val own = acquire_concrete_tldr_v1(request_in(holder, [I64_KEY], "箱"))
expect(own.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(concrete_tldr_field_type_key(own, 0)).to_equal(key)
```

</details>

#### rule: argument nesting is bounded by the instantiation depth limit

#### an argument nested exactly to the limit is accepted, one level more is refused

- Cell<T> stores T itself, so the field is as deep as the argument
   - Expected: at_limit.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: concrete_tldr_field_type_key(at_limit, 0) equals `nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT)`
- one more Array level
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: over.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: over.error equals `argument nesting exceeds the instantiation depth limit at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-4
step("Cell<T> stores T itself, so the field is as deep as the argument")
val at_limit = acquire(cell_template(), [nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT)])
expect(at_limit.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(concrete_tldr_field_type_key(at_limit, 0)).to_equal(nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT))
step("one more Array level")
val over = acquire(cell_template(), [nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT + 1)])
expect(over.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(over.error).to_equal("argument nesting exceeds the instantiation depth limit at position 0")
```

</details>

#### rule: `any` is an argument only in unsafe or script code

#### Box<Any> from safe code is refused

- module B names Box<Any> outside any unsafe region
- the request is a diagnostic, never a view with a key
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals ``any` argument outside unsafe or script code at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-3
step("module B names Box<Any> outside any unsafe region")
val view = acquire(box_template(), [ANY_KEY])
step("the request is a diagnostic, never a view with a key")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("`any` argument outside unsafe or script code at position 0")
```

</details>

#### an `any` nested inside an argument is refused as well

- Box<[Any]>: the `any` is inside an Array
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(box_template(), [ARRAY_PREFIX + ANY_KEY]).error equals ``any` argument outside unsafe or script code at position 0`
- Box<Dict<text, Any>>: the `any` is the second argument of the application
   - Expected: acquire(box_template(), ["a4:Dictl2:" + TEXT_KEY + ANY_KEY]).error equals ``any` argument outside unsafe or script code at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<[Any]>: the `any` is inside an Array")
expect(acquire(box_template(), [ARRAY_PREFIX + ANY_KEY]).error).to_equal("`any` argument outside unsafe or script code at position 0")
step("Box<Dict<text, Any>>: the `any` is the second argument of the application")
expect(acquire(box_template(), ["a4:Dictl2:" + TEXT_KEY + ANY_KEY]).error).to_equal("`any` argument outside unsafe or script code at position 0")
```

</details>

#### an application whose constructor is named Any is refused as well

- Box<Any<>> from safe code: `Any` as the constructor of a zero-argument application
- the constructor name is checked like a constant
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(box_template(), [ANY_CONSTRUCTOR_KEY]).error equals ``any` argument outside unsafe or script code at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<Any<>> from safe code: `Any` as the constructor of a zero-argument application")
step("the constructor name is checked like a constant")
expect(acquire(box_template(), [ANY_CONSTRUCTOR_KEY]).error).to_equal("`any` argument outside unsafe or script code at position 0")
```

</details>

#### the same request from unsafe or script code is an ordinary Concrete instance

- Box<Any> asked from an unsafe region
- the view is Concrete and its field holds the tagged `Any` word
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: view.error equals ``
   - Expected: concrete_tldr_field_type_key(view, ITEM_FIELD) equals `ARRAY_PREFIX + ANY_KEY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<Any> asked from an unsafe region")
var unsafe_use = request(box_template(), [ANY_KEY])
unsafe_use.admission = GenericNeedAdmissionV1.Unsafe
val view = acquire_concrete_tldr_v1(unsafe_use)
step("the view is Concrete and its field holds the tagged `Any` word")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(view.error).to_equal("")
expect(concrete_tldr_field_type_key(view, ITEM_FIELD)).to_equal(ARRAY_PREFIX + ANY_KEY)
```

</details>

<details>
<summary>Advanced: a refused later argument wins over an open earlier one</summary>

#### a refused later argument wins over an open earlier one

- Pair<U, Any> from safe code: the first argument is open, the second is `any`
- the view is Unresolved, not Partial
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals ``any` argument outside unsafe or script code at position 1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pair<U, Any> from safe code: the first argument is open, the second is `any`")
val view = acquire(pair_template(), [OPEN_U_KEY, ANY_KEY])
step("the view is Unresolved, not Partial")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("`any` argument outside unsafe or script code at position 1")
```

</details>


</details>

#### rule: every generic field must instantiate within the depth limit

#### Box<T> with field [T] at an argument of exactly the limit exceeds it in the field

- the argument is within the limit, but the field [T] adds one level
- the field is named in the refusal
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `field item exceeds the instantiation depth limit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-4
step("the argument is within the limit, but the field [T] adds one level")
val view = acquire(box_template(), [nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT)])
step("the field is named in the refusal")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("field item exceeds the instantiation depth limit")
```

</details>

#### rule: a field holding `any` is handed only to unsafe or script code

#### Holder<i64>, whose field item is Any, is refused from safe code and Concrete from unsafe or script code

- Holder<i64> from safe code: the argument is closed, the field item is Any
   - Expected: safe.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: safe.error equals `field item holds `any` outside unsafe or script code`
- the same request from an unsafe block
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: from_unsafe.closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: concrete_tldr_field_type_key(from_unsafe, ITEM_FIELD) equals `ANY_KEY`
- the same request from a script unit
   - Expected: from_script.closure_status equals `GENERIC_CLOSURE_CONCRETE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-3
step("Holder<i64> from safe code: the argument is closed, the field item is Any")
val safe = acquire(holder_of_any(), [I64_KEY])
expect(safe.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(safe.error).to_equal("field item holds `any` outside unsafe or script code")
step("the same request from an unsafe block")
val from_unsafe = acquire_concrete_tldr_v1(request_from(holder_of_any(), [I64_KEY], GenericNeedAdmissionV1.Unsafe))
expect(from_unsafe.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(concrete_tldr_field_type_key(from_unsafe, ITEM_FIELD)).to_equal(ANY_KEY)
step("the same request from a script unit")
val from_script = acquire_concrete_tldr_v1(request_from(holder_of_any(), [I64_KEY], GenericNeedAdmissionV1.Script))
expect(from_script.closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
```

</details>

<details>
<summary>Advanced: Box<Any> from safe code is still stopped by the argument rule first</summary>

#### Box<Any> from safe code is still stopped by the argument rule first

- Box<Any> from safe code: both the argument and the instantiated field hold `any`
- the argument rule is the one reported
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: acquire(box_template(), [ANY_KEY]).error equals ``any` argument outside unsafe or script code at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<Any> from safe code: both the argument and the instantiated field hold `any`")
step("the argument rule is the one reported")
expect(acquire(box_template(), [ANY_KEY]).error).to_equal("`any` argument outside unsafe or script code at position 0")
```

</details>


</details>

#### rule: every generic field type key must be well formed

#### a template whose field key was damaged is refused, naming the field

- truncate the item field key of a Box entry
- the request is refused and names the field
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `malformed type key of field item`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("truncate the item field key of a Box entry")
val damaged = with_field_type_key(box_template(), ITEM_FIELD, ARRAY_PREFIX)
val view = acquire(damaged, [I64_KEY])
step("the request is refused and names the field")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("malformed type key of field item")
```

</details>

#### a stored field key nested past the limit is refused before it is read recursively

- replace the item field key of a Box entry by Array nested 33 deep, without any binder
- the iterative key check refuses it and names the field
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `field item exceeds the instantiation depth limit`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-4
step("replace the item field key of a Box entry by Array nested 33 deep, without any binder")
val deep = with_field_type_key(box_template(), ITEM_FIELD, nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT + 1))
val view = acquire(deep, [I64_KEY])
step("the iterative key check refuses it and names the field")
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("field item exceeds the instantiation depth limit")
```

</details>

#### rule: a crafted deep argument is refused cheaply

#### an argument nested twenty thousand deep is refused with the depth error, not a stack overflow

- build Array<...<i64>...> nested 20000 deep and ask for Cell of it
- the key check stops at the limit; the recursive reader never sees the key
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `argument nesting exceeds the instantiation depth limit at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-4
step("build Array<...<i64>...> nested 20000 deep and ask for Cell of it")
val deep = nested_array(20000)
step("the key check stops at the limit; the recursive reader never sees the key")
val view = acquire(cell_template(), [deep])
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("argument nesting exceeds the instantiation depth limit at position 0")
```

</details>

#### the leaf's key depth limit is the instantiation depth limit

- compare GENERIC_NEED_KEY_DEPTH_LIMIT of the leaf with GENERIC_INSTANTIATION_DEPTH_LIMIT
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: GENERIC_NEED_KEY_DEPTH_LIMIT equals `GENERIC_INSTANTIATION_DEPTH_LIMIT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("compare GENERIC_NEED_KEY_DEPTH_LIMIT of the leaf with GENERIC_INSTANTIATION_DEPTH_LIMIT")
expect(GENERIC_NEED_KEY_DEPTH_LIMIT).to_equal(GENERIC_INSTANTIATION_DEPTH_LIMIT)
```

</details>

#### rule: the roots of a request are admissible digests

#### an untagged constraint root or profile digest is refused, naming the root

- Box<i64> with the constraint root \
- both are Unresolved, so a Concrete view always makes a valid row
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: a.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: a.error equals `constraint root is not an admissible digest`
   - Expected: b.error equals `profile digest is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-1
step("Box<i64> with the constraint root \"\" and with the profile digest \"profile-a\"")
var no_constraint = request(box_template(), [I64_KEY])
no_constraint.constraint_root = ""
var raw_profile = request(box_template(), [I64_KEY])
raw_profile.profile_digest = "profile-a"
step("both are Unresolved, so a Concrete view always makes a valid row")
val a = acquire_concrete_tldr_v1(no_constraint)
val b = acquire_concrete_tldr_v1(raw_profile)
expect(a.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(a.error).to_equal("constraint root is not an admissible digest")
expect(b.error).to_equal("profile digest is not an admissible digest")
```

</details>

#### the producer turns a bad root into one diagnostic instead of failing the module

- module B uses Box<i64> once with good roots and once with an empty constraint root
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `constraint root is not an admissible digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses Box<i64> once with good roots and once with an empty constraint root")
var bad = request(box_template(), [I64_KEY])
bad.constraint_root = ""
val production = produce([use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT),
    use_in_b(bad, TEXT_USE_AT)])
expect(production.set.rows.len()).to_equal(ONE_ROW)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal("constraint root is not an admissible digest")
```

</details>

#### rule: every spelling of `any` reaches the admission check through the projector

#### any, Any and __any project to the one key c3:Any, alone and nested

- project fields written any, Any, __any, [any], any?, Dict<text, any> and Box<[any]>
   - Expected: generic_type_text_key_v1(d, "any").unwrap() equals `ANY_KEY`
   - Expected: generic_type_text_key_v1(d, "Any").unwrap() equals `ANY_KEY`
   - Expected: generic_type_text_key_v1(d, "__any").unwrap() equals `ANY_KEY`
   - Expected: generic_type_text_key_v1(d, "[any]").unwrap() equals `ARRAY_PREFIX + ANY_KEY`
   - Expected: generic_type_text_key_v1(d, "any?").unwrap() equals `"a8:Optionall1:" + ANY_KEY`
   - Expected: generic_type_text_key_v1(d, "Dict<text, any>").unwrap() equals `"a4:Dictl2:" + TEXT_KEY + ANY_KEY`
   - Expected: generic_type_text_key_v1(d, "Box<[any]>").unwrap() equals `"a13:Named:pkg.Boxl1:" + ARRAY_PREFIX + ANY_KEY`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-3
step("project fields written any, Any, __any, [any], any?, Dict<text, any> and Box<[any]>")
val d = decl("pkg", "Probe", ["T"], [])
expect(generic_type_text_key_v1(d, "any").unwrap()).to_equal(ANY_KEY)
expect(generic_type_text_key_v1(d, "Any").unwrap()).to_equal(ANY_KEY)
expect(generic_type_text_key_v1(d, "__any").unwrap()).to_equal(ANY_KEY)
expect(generic_type_text_key_v1(d, "[any]").unwrap()).to_equal(ARRAY_PREFIX + ANY_KEY)
expect(generic_type_text_key_v1(d, "any?").unwrap()).to_equal("a8:Optionall1:" + ANY_KEY)
expect(generic_type_text_key_v1(d, "Dict<text, any>").unwrap()).to_equal("a4:Dictl2:" + TEXT_KEY + ANY_KEY)
expect(generic_type_text_key_v1(d, "Box<[any]>").unwrap()).to_equal("a13:Named:pkg.Boxl1:" + ARRAY_PREFIX + ANY_KEY)
```

</details>

#### `any` with type arguments is not a type

- project the field type any<i64>
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_type_text_key_v1(d, "any<i64>").unwrap_err() equals ``any` takes no type arguments in 'any<i64>'`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("project the field type any<i64>")
val d = decl("pkg", "Probe", ["T"], [])
expect(generic_type_text_key_v1(d, "any<i64>").unwrap_err()).to_equal("`any` takes no type arguments in 'any<i64>'")
```

</details>

#### each projected spelling is refused from safe code and admitted from unsafe and script code

- acquire Box<key> for the projected key of every spelling, from each admission
   - Expected: acquire(box_template(), [key]).error equals ``any` argument outside unsafe or script code at position 0`
   - Expected: acquire_concrete_tldr_v1(request_from(box_template(), [key], GenericNeedAdmissionV1.Unsafe)).closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: acquire_concrete_tldr_v1(request_from(box_template(), [key], GenericNeedAdmissionV1.Script)).closure_status equals `GENERIC_CLOSURE_CONCRETE`
- the leaf checks refuse the same key from a safe origin
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: generic_open_need_key_check_v1(key, GenericNeedAdmissionV1.Safe).unwrap_err() equals ``any` argument from a safe origin`
   - Expected: generic_closed_need_key_check_v1(key, GenericNeedAdmissionV1.Safe).unwrap_err() equals ``any` argument from a safe origin`
   - Expected: generic_closed_need_key_check_v1(key, GenericNeedAdmissionV1.Unsafe).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-3
step("acquire Box<key> for the projected key of every spelling, from each admission")
val d = decl("pkg", "Probe", ["T"], [])
for spelling in ["any", "Any", "__any", "[any]", "any?", "Dict<text, any>", "Box<[any]>"]:
    val key = generic_type_text_key_v1(d, spelling).unwrap()
    expect(acquire(box_template(), [key]).error).to_equal("`any` argument outside unsafe or script code at position 0")
    expect(acquire_concrete_tldr_v1(request_from(box_template(), [key], GenericNeedAdmissionV1.Unsafe)).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
    expect(acquire_concrete_tldr_v1(request_from(box_template(), [key], GenericNeedAdmissionV1.Script)).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
    step("the leaf checks refuse the same key from a safe origin")
    expect(generic_open_need_key_check_v1(key, GenericNeedAdmissionV1.Safe).unwrap_err()).to_equal("`any` argument from a safe origin")
    expect(generic_closed_need_key_check_v1(key, GenericNeedAdmissionV1.Safe).unwrap_err()).to_equal("`any` argument from a safe origin")
    expect(generic_closed_need_key_check_v1(key, GenericNeedAdmissionV1.Unsafe).is_ok()).to_equal(true)
```

</details>

#### a field written lowercase any is a field holding `any`

- Holder<T> with field item: any, asked as Holder<i64> from safe code
   - Expected: view.closure_status equals `GENERIC_CLOSURE_UNRESOLVED`
   - Expected: view.error equals `field item holds `any` outside unsafe or script code`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Holder<T> with field item: any, asked as Holder<i64> from safe code")
val holder = project_generic_template_v2(decl("pkg", "Holder", ["T"], [field("item", "any"), field("tag", "T")])).unwrap()
val view = acquire(holder, [I64_KEY])
expect(view.closure_status).to_equal(GENERIC_CLOSURE_UNRESOLVED)
expect(view.error).to_equal("field item holds `any` outside unsafe or script code")
```

</details>

#### a key spelled with a lowercase any constant is recognised too

- acquire Box<c3:any> and Box<c5:__any>, keys no projector writes, from safe code
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: acquire(box_template(), ["c3:any"]).error equals ``any` argument outside unsafe or script code at position 0`
   - Expected: acquire(box_template(), ["c5:__any"]).error equals ``any` argument outside unsafe or script code at position 0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("acquire Box<c3:any> and Box<c5:__any>, keys no projector writes, from safe code")
expect(acquire(box_template(), ["c3:any"]).error).to_equal("`any` argument outside unsafe or script code at position 0")
expect(acquire(box_template(), ["c5:__any"]).error).to_equal("`any` argument outside unsafe or script code at position 0")
```

</details>

### resolved needs of a Concrete instance

#### substituting the instance's arguments into the template's open needs

#### Box<text> needs Lit<i64>, Pair<text, i64> and Vec<[text]>, in canonical order

- Box<T> needs Vec<[T]> (call), Pair<T, i64> (construct) and Lit<i64> (call)
- each binder is replaced by text; rows are sorted by callee, then arguments
   - Text capture: after_step
   - Evidence: text output verified by 7 expected checks
   - Expected: needs.len() equals `THREE_NEEDS`
   - Expected: needs[0].callee_template_id equals `LITERAL_TEMPLATE`
   - Expected: needs[0].arg_keys equals `[I64_KEY]`
   - Expected: needs[1].callee_template_id equals `PAIR_TEMPLATE`
   - Expected: needs[1].arg_keys equals `[TEXT_KEY, I64_KEY]`
   - Expected: needs[2].callee_template_id equals `VEC_TEMPLATE`
   - Expected: needs[2].arg_keys equals `[ARRAY_PREFIX + TEXT_KEY]`
- spans and causes are carried over unchanged
   - Expected: needs[1].span.start.value equals `PAIR_NEED_START`
   - Expected: needs[1].span.end.value equals `PAIR_NEED_END`
   - Expected: needs[1].cause equals `GENERIC_NEED_CAUSE_CONSTRUCT`
   - Expected: needs[2].span.start.value equals `VEC_NEED_START`
   - Expected: needs[2].span.end.value equals `VEC_NEED_END`
   - Expected: needs[2].cause equals `GENERIC_NEED_CAUSE_CALL`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-6
step("Box<T> needs Vec<[T]> (call), Pair<T, i64> (construct) and Lit<i64> (call)")
val needs = needs_of(request(box_with_needs(), [TEXT_KEY]))
step("each binder is replaced by text; rows are sorted by callee, then arguments")
expect(needs.len()).to_equal(THREE_NEEDS)
expect(needs[0].callee_template_id).to_equal(LITERAL_TEMPLATE)
expect(needs[0].arg_keys).to_equal([I64_KEY])
expect(needs[1].callee_template_id).to_equal(PAIR_TEMPLATE)
expect(needs[1].arg_keys).to_equal([TEXT_KEY, I64_KEY])
expect(needs[2].callee_template_id).to_equal(VEC_TEMPLATE)
expect(needs[2].arg_keys).to_equal([ARRAY_PREFIX + TEXT_KEY])
step("spans and causes are carried over unchanged")
expect(needs[1].span.start.value).to_equal(PAIR_NEED_START)
expect(needs[1].span.end.value).to_equal(PAIR_NEED_END)
expect(needs[1].cause).to_equal(GENERIC_NEED_CAUSE_CONSTRUCT)
expect(needs[2].span.start.value).to_equal(VEC_NEED_START)
expect(needs[2].span.end.value).to_equal(VEC_NEED_END)
expect(needs[2].cause).to_equal(GENERIC_NEED_CAUSE_CALL)
```

</details>

#### a need that mentions no binder is the same for every instance

- resolve the needs of Box<text> and of Box<i64>
- both carry Lit<i64> unchanged
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: for_text[0].callee_template_id equals `LITERAL_TEMPLATE`
   - Expected: for_i64[0].callee_template_id equals `LITERAL_TEMPLATE`
   - Expected: for_i64[0].arg_keys equals `for_text[0].arg_keys`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("resolve the needs of Box<text> and of Box<i64>")
val for_text = needs_of(request(box_with_needs(), [TEXT_KEY]))
val for_i64 = needs_of(request(box_with_needs(), [I64_KEY]))
step("both carry Lit<i64> unchanged")
expect(for_text[0].callee_template_id).to_equal(LITERAL_TEMPLATE)
expect(for_i64[0].callee_template_id).to_equal(LITERAL_TEMPLATE)
expect(for_i64[0].arg_keys).to_equal(for_text[0].arg_keys)
```

</details>

#### Box<i64> resolves to other rows, and its needs digest and needs key move with them

- resolve the needs of Box<i64> and of Box<text>
   - Expected: for_i64[1].arg_keys equals `[I64_KEY, I64_KEY]`
   - Expected: for_i64[2].arg_keys equals `[ARRAY_I64_KEY]`
- the identity digests of the two resolved lists differ
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: digest_i64 == digest_text is false
- for one and the same concrete key, the needs key follows the digest


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-7
step("resolve the needs of Box<i64> and of Box<text>")
val vi = acquire(box_with_needs(), [I64_KEY])
val for_i64 = needs_of(request(box_with_needs(), [I64_KEY]))
val for_text = needs_of(request(box_with_needs(), [TEXT_KEY]))
expect(for_i64[1].arg_keys).to_equal([I64_KEY, I64_KEY])
expect(for_i64[2].arg_keys).to_equal([ARRAY_I64_KEY])
step("the identity digests of the two resolved lists differ")
val digest_i64 = generic_open_needs_identity_digest_v1(for_i64)
val digest_text = generic_open_needs_identity_digest_v1(for_text)
expect(digest_i64 == digest_text).to_equal(false)
step("for one and the same concrete key, the needs key follows the digest")
expect(generic_instance_needs_key_v1(vi.semantic_key, digest_i64) ==
    generic_instance_needs_key_v1(vi.semantic_key, digest_text)).to_equal(false)
```

</details>

#### two open needs that become the same closed need appear once

- f<T> needs f<T> and f<i64> at the same span for the same cause
- at T = i64 both rows read f<i64>
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needs.len() equals `ONE_NEED`
   - Expected: needs[0].arg_keys equals `[I64_KEY]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("f<T> needs f<T> and f<i64> at the same span for the same cause")
val entry = filled(fun_template(), [
    need(FUN_TEMPLATE, [FUN_BINDER_KEY], 5, 9, GENERIC_NEED_CAUSE_CALL),
    need(FUN_TEMPLATE, [I64_KEY], 5, 9, GENERIC_NEED_CAUSE_CALL)])
step("at T = i64 both rows read f<i64>")
val needs = needs_of(request(entry, [I64_KEY]))
expect(needs.len()).to_equal(ONE_NEED)
expect(needs[0].arg_keys).to_equal([I64_KEY])
```

</details>

#### a slot filled with no rows resolves to no needs

- Box<T> whose open needs were filled with an empty list
- the result is Ok and empty
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: result.is_ok() is true
   - Expected: result.unwrap().len() equals `NO_NEEDS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> whose open needs were filled with an empty list")
val none: [GenericOpenNeedV1] = []
val result = generic_resolved_needs_v1(request(filled(box_template(), none), [I64_KEY]))
step("the result is Ok and empty")
expect(result.is_ok()).to_equal(true)
expect(result.unwrap().len()).to_equal(NO_NEEDS)
```

</details>

#### a resolved need keeps the callee's module and symbol

- Box<T> needs Vec<[T]> from module pkg, symbol pkg.Vec
- Box<i64> resolves it; the replay names stay the written ones
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needs[0].callee_module equals `CALLEE_MODULE`
   - Expected: needs[0].callee_symbol equals `pkg.Vec`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> needs Vec<[T]> from module pkg, symbol pkg.Vec")
val entry = filled(box_template(), [need(VEC_TEMPLATE, [ARRAY_PREFIX + BOX_BINDER_KEY], 1, 2, GENERIC_NEED_CAUSE_CALL, "pkg.Vec")])
step("Box<i64> resolves it; the replay names stay the written ones")
val needs = needs_of(request(entry, [I64_KEY]))
expect(needs[0].callee_module).to_equal(CALLEE_MODULE)
expect(needs[0].callee_symbol).to_equal("pkg.Vec")
```

</details>

#### admission: `any` in a resolved need only from unsafe or script code

#### a need holding `any` written in safe template code cannot be filled

- Box<T>'s body, written in safe code, needs Vec<[Any]>
- the write-once fill refuses the slot
   - Text capture: after_step


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-3
step("Box<T>'s body, written in safe code, needs Vec<[Any]>")
val rows = [need(VEC_TEMPLATE, [ARRAY_PREFIX + ANY_KEY], 1, 2, GENERIC_NEED_CAUSE_CALL)]
step("the write-once fill refuses the slot")
expect(generic_template_fill_open_needs_v1(box_template(), rows).unwrap_err()).to_equal(
    "open needs of pkg.Box: `any` argument from a safe origin")
```

</details>

#### a hand-built slot with such a row is refused when the needs are resolved

- the same Safe-written Vec<[Any]> row placed in the slot without the fill check
- the written rows are checked first, whatever the instance admission
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needs_error(request(entry, [I64_KEY])) equals `open needs of pkg.Box: `any` argument from a safe origin`
- Box<i64> from an unsafe block cannot lend the row its admission
   - Expected: needs_error(request_from(entry, [I64_KEY], GenericNeedAdmissionV1.Unsafe)) equals `open needs of pkg.Box: `any` argument from a safe origin`
- nor can a script unit
   - Expected: needs_error(request_from(entry, [I64_KEY], GenericNeedAdmissionV1.Script)) equals `open needs of pkg.Box: `any` argument from a safe origin`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("the same Safe-written Vec<[Any]> row placed in the slot without the fill check")
val entry = hand_filled(box_template(), [need(VEC_TEMPLATE, [ARRAY_PREFIX + ANY_KEY], 1, 2, GENERIC_NEED_CAUSE_CALL)])
step("the written rows are checked first, whatever the instance admission")
expect(needs_error(request(entry, [I64_KEY]))).to_equal("open needs of pkg.Box: `any` argument from a safe origin")
step("Box<i64> from an unsafe block cannot lend the row its admission")
expect(needs_error(request_from(entry, [I64_KEY], GenericNeedAdmissionV1.Unsafe))).to_equal("open needs of pkg.Box: `any` argument from a safe origin")
step("nor can a script unit")
expect(needs_error(request_from(entry, [I64_KEY], GenericNeedAdmissionV1.Script))).to_equal("open needs of pkg.Box: `any` argument from a safe origin")
```

</details>

#### a need holding `any` written in unsafe or script code resolves and keeps its own admission

- Box<T> needs Vec<[Any]>, written in an unsafe block; Box<i64> is used from safe code
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: from_unsafe[0].arg_keys equals `[ARRAY_PREFIX + ANY_KEY]`
   - Expected: from_unsafe[0].admission == GenericNeedAdmissionV1.Unsafe is true
- the same need written in script code
   - Expected: from_script[0].admission == GenericNeedAdmissionV1.Script is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> needs Vec<[Any]>, written in an unsafe block; Box<i64> is used from safe code")
val unsafe_need = filled(box_template(), [need(VEC_TEMPLATE, [ARRAY_PREFIX + ANY_KEY], 1, 2,
    GENERIC_NEED_CAUSE_CALL, CALLEE_SYMBOL, GenericNeedAdmissionV1.Unsafe)])
val from_unsafe = needs_of(request(unsafe_need, [I64_KEY]))
expect(from_unsafe[0].arg_keys).to_equal([ARRAY_PREFIX + ANY_KEY])
expect(from_unsafe[0].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
step("the same need written in script code")
val script_need = filled(box_template(), [need(VEC_TEMPLATE, [ARRAY_PREFIX + ANY_KEY], 1, 2,
    GENERIC_NEED_CAUSE_CALL, CALLEE_SYMBOL, GenericNeedAdmissionV1.Script)])
val from_script = needs_of(request(script_need, [I64_KEY]))
expect(from_script[0].admission == GenericNeedAdmissionV1.Script).to_equal(true)
```

</details>

#### Box<Any> from unsafe or script code resolves its safe need Vec<[T]> to Vec<[Any]> as Unsafe, byte identical whoever asked

- Box<T> needs Vec<[T]>, written in safe code
- Box<Any> requested from an unsafe block
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: from_unsafe[0].arg_keys equals `[ARRAY_PREFIX + ANY_KEY]`
   - Expected: from_unsafe[0].admission == GenericNeedAdmissionV1.Unsafe is true
- Box<Any> requested from a script unit
   - Expected: from_script[0].arg_keys equals `[ARRAY_PREFIX + ANY_KEY]`
   - Expected: from_script[0].admission == GenericNeedAdmissionV1.Unsafe is true
- the unsafe and the script resolution encode to the same bytes
   - Expected: script_bytes equals `unsafe_bytes`
- Box<Any> from safe code is refused, because acquisition is Unresolved
   - Expected: needs_error(request(entry, [ANY_KEY])) equals `resolved needs require a Concrete view, got Unresolved`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> needs Vec<[T]>, written in safe code")
val entry = filled(box_template(), [need(VEC_TEMPLATE, [ARRAY_PREFIX + BOX_BINDER_KEY], 1, 2, GENERIC_NEED_CAUSE_CALL)])
step("Box<Any> requested from an unsafe block")
val from_unsafe = needs_of(request_from(entry, [ANY_KEY], GenericNeedAdmissionV1.Unsafe))
expect(from_unsafe[0].arg_keys).to_equal([ARRAY_PREFIX + ANY_KEY])
expect(from_unsafe[0].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
step("Box<Any> requested from a script unit")
val from_script = needs_of(request_from(entry, [ANY_KEY], GenericNeedAdmissionV1.Script))
expect(from_script[0].arg_keys).to_equal([ARRAY_PREFIX + ANY_KEY])
expect(from_script[0].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
step("the unsafe and the script resolution encode to the same bytes")
val unsafe_bytes = generic_open_needs_slot_encode_v1(GenericOpenNeedsSlotV1.Filled(from_unsafe)).unwrap()
val script_bytes = generic_open_needs_slot_encode_v1(GenericOpenNeedsSlotV1.Filled(from_script)).unwrap()
expect(script_bytes).to_equal(unsafe_bytes)
step("Box<Any> from safe code is refused, because acquisition is Unresolved")
expect(needs_error(request(entry, [ANY_KEY]))).to_equal("resolved needs require a Concrete view, got Unresolved")
```

</details>

#### a safe need with no `any` stays Safe, so one key resolves to identical bytes from a safe and an unsafe requester

- Box<i64>, whose safe needs are Vec<[T]>, Pair<T, i64> and Lit<i64>, asked from safe and from unsafe code
- every resolved need is Safe in both, and the encoded slots are byte identical
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: n.admission == GenericNeedAdmissionV1.Safe is true
   - Expected: unsafe_bytes equals `safe_bytes`
- the view key is the same too: a ConcreteTldrKey carries no admission
   - Expected: acquire_concrete_tldr_v1(request_from(box_with_needs(), [I64_KEY], GenericNeedAdmissionV1.Unsafe)).semantic_key equals `acquire(box_with_needs(), [I64_KEY]).semantic_key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-6
step("Box<i64>, whose safe needs are Vec<[T]>, Pair<T, i64> and Lit<i64>, asked from safe and from unsafe code")
val from_safe = needs_of(request(box_with_needs(), [I64_KEY]))
val from_unsafe = needs_of(request_from(box_with_needs(), [I64_KEY], GenericNeedAdmissionV1.Unsafe))
step("every resolved need is Safe in both, and the encoded slots are byte identical")
for n in from_unsafe:
    expect(n.admission == GenericNeedAdmissionV1.Safe).to_equal(true)
val safe_bytes = generic_open_needs_slot_encode_v1(GenericOpenNeedsSlotV1.Filled(from_safe)).unwrap()
val unsafe_bytes = generic_open_needs_slot_encode_v1(GenericOpenNeedsSlotV1.Filled(from_unsafe)).unwrap()
expect(unsafe_bytes).to_equal(safe_bytes)
step("the view key is the same too: a ConcreteTldrKey carries no admission")
expect(acquire_concrete_tldr_v1(request_from(box_with_needs(), [I64_KEY], GenericNeedAdmissionV1.Unsafe)).semantic_key).to_equal(acquire(box_with_needs(), [I64_KEY]).semantic_key)
```

</details>

#### an unsafe need without `any` keeps Unsafe whoever asks

- Box<T> needs Lit<i64>, written in an unsafe block, asked from safe and from script code
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: needs_of(request(entry, [I64_KEY]))[0].admission == GenericNeedAdmissionV1.Unsafe is true
   - Expected: needs_of(request_from(entry, [I64_KEY], GenericNeedAdmissionV1.Script))[0].admission == GenericNeedAdmissionV1.Unsafe is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> needs Lit<i64>, written in an unsafe block, asked from safe and from script code")
val entry = filled(box_template(), [need(LITERAL_TEMPLATE, [I64_KEY], 1, 2,
    GENERIC_NEED_CAUSE_CALL, CALLEE_SYMBOL, GenericNeedAdmissionV1.Unsafe)])
expect(needs_of(request(entry, [I64_KEY]))[0].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
expect(needs_of(request_from(entry, [I64_KEY], GenericNeedAdmissionV1.Script))[0].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
```

</details>

#### refusals: only a request that acquires Concrete, with filled closing needs, resolves

#### a request that acquires a Partial or Unresolved view is refused with its state

- a Partial view, Box<U>
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needs_error(request(box_with_needs(), [OPEN_U_KEY])) equals `resolved needs require a Concrete view, got Partial`
- an Unresolved view, Box<Any> from safe code
   - Expected: needs_error(request(box_with_needs(), [ANY_KEY])) equals `resolved needs require a Concrete view, got Unresolved`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-5
step("a Partial view, Box<U>")
expect(needs_error(request(box_with_needs(), [OPEN_U_KEY]))).to_equal("resolved needs require a Concrete view, got Partial")
step("an Unresolved view, Box<Any> from safe code")
expect(needs_error(request(box_with_needs(), [ANY_KEY]))).to_equal("resolved needs require a Concrete view, got Unresolved")
```

</details>

#### an unfilled slot is refused, which is not the same as no needs

- Box<i64> from a template whose open needs are still absent
- the reader is told to await the slot
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needs_error(request(box_template(), [I64_KEY])) equals `open needs of pkg.Box are not filled`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<i64> from a template whose open needs are still absent")
step("the reader is told to await the slot")
expect(needs_error(request(box_template(), [I64_KEY]))).to_equal("open needs of pkg.Box are not filled")
```

</details>

#### there is no view to edit: a bad argument key or count is refused by acquisition

- Box<i64> with a damaged argument key c9:i64
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needs_error(request(box_with_needs(), ["c9:i64"])) equals `resolved needs require a Concrete view, got Unresolved`
- Box with two arguments
   - Expected: needs_error(request(box_with_needs(), [TEXT_KEY, I64_KEY])) equals `resolved needs require a Concrete view, got Unresolved`
- Box with no argument
   - Expected: needs_error(request(box_with_needs(), no_args)) equals `resolved needs require a Concrete view, got Unresolved`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-10
step("Box<i64> with a damaged argument key c9:i64")
expect(needs_error(request(box_with_needs(), ["c9:i64"]))).to_equal("resolved needs require a Concrete view, got Unresolved")
step("Box with two arguments")
expect(needs_error(request(box_with_needs(), [TEXT_KEY, I64_KEY]))).to_equal("resolved needs require a Concrete view, got Unresolved")
step("Box with no argument")
val no_args: [text] = []
expect(needs_error(request(box_with_needs(), no_args))).to_equal("resolved needs require a Concrete view, got Unresolved")
```

</details>

#### a need that mentions a variable foreign to the template stays open and is refused

- Box<T> needs pkg.Other<X> where X is not a binder of Box
- the need does not close under T = i64 and is named by its callee symbol
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needs_error(request(entry, [I64_KEY])) equals `need of pkg.Other is open`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T> needs pkg.Other<X> where X is not a binder of Box")
val entry = filled(box_template(), [need("sha256:open", [FOREIGN_X_KEY], 1, 2, GENERIC_NEED_CAUSE_CALL, "pkg.Other")])
step("the need does not close under T = i64 and is named by its callee symbol")
expect(needs_error(request(entry, [I64_KEY]))).to_equal("need of pkg.Other is open")
```

</details>

#### a need that nests past the depth limit after substitution is refused

- Cell<T> needs pkg.Deep<[T]>; the instance argument is already at the limit
- the instance itself is Concrete, its need is refused for depth
   - Text capture: after_step
   - Evidence: text output verified by 2 expected checks
   - Expected: acquire_concrete_tldr_v1(r).closure_status equals `GENERIC_CLOSURE_CONCRETE`
   - Expected: needs_error(r) equals `need of pkg.Deep is depth`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-4
step("Cell<T> needs pkg.Deep<[T]>; the instance argument is already at the limit")
val entry = filled(cell_template(), [need("sha256:deep", [ARRAY_PREFIX + CELL_BINDER_KEY], 1, 2, GENERIC_NEED_CAUSE_CALL, "pkg.Deep")])
val r = request(entry, [nested_array(GENERIC_INSTANTIATION_DEPTH_LIMIT)])
step("the instance itself is Concrete, its need is refused for depth")
expect(acquire_concrete_tldr_v1(r).closure_status).to_equal(GENERIC_CLOSURE_CONCRETE)
expect(needs_error(r)).to_equal("need of pkg.Deep is depth")
```

</details>

<details>
<summary>Advanced: a hand-built slot whose need key does not parse is refused with the row check</summary>

#### a hand-built slot whose need key does not parse is refused with the row check

- Box<T>'s slot holds pkg.Junk<zz> without the fill check (the fill refuses zz)
- Box<i64>: the written rows are checked before substitution
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: needs_error(request(entry, [I64_KEY])) equals `open needs of pkg.Box: argument key is not a type key`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<T>'s slot holds pkg.Junk<zz> without the fill check (the fill refuses zz)")
val entry = hand_filled(box_template(), [need("sha256:junk", ["zz"], 1, 2, GENERIC_NEED_CAUSE_CALL, "pkg.Junk")])
step("Box<i64>: the written rows are checked before substitution")
expect(needs_error(request(entry, [I64_KEY]))).to_equal("open needs of pkg.Box: argument key is not a type key")
```

</details>


</details>

### needed-instance producer of a module (plan S3-F2)

#### acceptance: module B uses Box<i64> twice and Box<text> once

#### writes two rows with three origins, which survive the companion round trip

- module B constructs Box<i64> at offsets 10 and 30 and Box<text> at 20
- the set is complete, has two rows and no diagnostic
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: set.completeness == NeededInstanceCompletenessV1.Complete is true
   - Expected: production.diagnostics.len() equals `NO_DIAGNOSTICS`
   - Expected: set.rows.len() equals `TWO_ROWS`
- Box<i64> holds the two origins in span order, Box<text> holds one: three in all
   - Expected: i64_row.origins.len() equals `TWO_ORIGINS`
   - Expected: i64_row.origins[0].span.start.value equals `FIRST_I64_USE_AT`
   - Expected: i64_row.origins[1].span.start.value equals `SECOND_I64_USE_AT`
   - Expected: text_row.origins.len() equals `ONE_ORIGIN`
   - Expected: i64_row.origins.len() + text_row.origins.len() equals `THREE_ORIGINS`
- needed_instance_companion_section_v1 then needed_instance_set_of_companion_v1 give the same set
   - Expected: companion.starts_with(NEEDED_INSTANCE_SECTION_PREFIX_V1) is true
   - Expected: back.digest equals `set.digest`
   - Expected: back.rows.len() equals `TWO_ROWS`
   - Expected: rows_with_key(back, vi.semantic_key)[0].origins.len() equals `TWO_ORIGINS`
   - Expected: needed_instance_companion_section_v1(back).unwrap() equals `companion`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-8
step("module B constructs Box<i64> at offsets 10 and 30 and Box<text> at 20")
val vi = acquire(box_template(), [I64_KEY])
val vt = acquire(box_template(), [TEXT_KEY])
val production = produce([
    use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT),
    use_in_b(request(box_template(), [TEXT_KEY]), TEXT_USE_AT),
    use_in_b(request(box_template(), [I64_KEY]), SECOND_I64_USE_AT)])
val set = production.set
step("the set is complete, has two rows and no diagnostic")
expect(set.completeness == NeededInstanceCompletenessV1.Complete).to_equal(true)
expect(production.diagnostics.len()).to_equal(NO_DIAGNOSTICS)
expect(set.rows.len()).to_equal(TWO_ROWS)
step("Box<i64> holds the two origins in span order, Box<text> holds one: three in all")
val i64_row = rows_with_key(set, vi.semantic_key)[0]
val text_row = rows_with_key(set, vt.semantic_key)[0]
expect(i64_row.origins.len()).to_equal(TWO_ORIGINS)
expect(i64_row.origins[0].span.start.value).to_equal(FIRST_I64_USE_AT)
expect(i64_row.origins[1].span.start.value).to_equal(SECOND_I64_USE_AT)
expect(text_row.origins.len()).to_equal(ONE_ORIGIN)
expect(i64_row.origins.len() + text_row.origins.len()).to_equal(THREE_ORIGINS)
step("needed_instance_companion_section_v1 then needed_instance_set_of_companion_v1 give the same set")
val companion = needed_instance_companion_section_v1(set).unwrap()
expect(companion.starts_with(NEEDED_INSTANCE_SECTION_PREFIX_V1)).to_equal(true)
val back = needed_instance_set_of_companion_v1(["summary|x", companion]).unwrap()
expect(back.digest).to_equal(set.digest)
expect(back.rows.len()).to_equal(TWO_ROWS)
expect(rows_with_key(back, vi.semantic_key)[0].origins.len()).to_equal(TWO_ORIGINS)
expect(needed_instance_companion_section_v1(back).unwrap()).to_equal(companion)
```

</details>

#### a Partial view writes no row and marks the set incomplete

- module B uses Box<U> with U still open
- no row, the set is Incomplete, and there is no diagnostic
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: production.set.rows.len() equals `NO_ROWS`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `NO_DIAGNOSTICS`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-8 REQ-CV-5
step("module B uses Box<U> with U still open")
val production = produce([use_in_b(request(box_template(), [OPEN_U_KEY]), FIRST_I64_USE_AT)])
step("no row, the set is Incomplete, and there is no diagnostic")
expect(production.set.rows.len()).to_equal(NO_ROWS)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(NO_DIAGNOSTICS)
```

</details>

#### what a row carries for a replay

#### a row names the template module and symbol and the three roots of its key

- module B uses Box<i64> under constraint root sha256:constraints
- identity fields are the view's
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: row.concrete_key equals `view.semantic_key`
   - Expected: row.template_id equals `view.template_id`
   - Expected: row.args_id equals `view.args_id`
   - Expected: row.arg_keys equals `[I64_KEY]`
   - Expected: row.param_kinds equals `[GENERIC_PARAM_KIND_TYPE]`
   - Expected: row.args_id equals `generic_args_id_v1(row.param_kinds, row.arg_keys)`
- module and roots come from the request, symbol and guard root from the template entry
   - Expected: row.template_module equals `TEMPLATE_MODULE`
   - Expected: row.template_symbol equals `box_template().symbol_id`
   - Expected: row.template_symbol equals `pkg.Box`
   - Expected: row.constraint_root equals `CONSTRAINT_ROOT`
   - Expected: row.profile_digest equals `PROFILE`
   - Expected: row.active_guard_root equals `box_template().active_guard_root`
- the row passes the row check: its key is recomputed from these fields
   - Expected: needed_instance_row_check_v1(row).is_ok() is true
- the companion round trip keeps every replay field
   - Expected: back.template_module equals `TEMPLATE_MODULE`
   - Expected: back.template_symbol equals `pkg.Box`
   - Expected: back.constraint_root equals `CONSTRAINT_ROOT`
   - Expected: back.profile_digest equals `PROFILE`
   - Expected: back.active_guard_root equals `row.active_guard_root`
   - Expected: back.param_kinds equals `row.param_kinds`


<details>
<summary>Executable SSpec</summary>

Runnable source: 30 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-9
step("module B uses Box<i64> under constraint root sha256:constraints")
var r = request(box_template(), [I64_KEY])
r.constraint_root = CONSTRAINT_ROOT
val view = acquire_concrete_tldr_v1(r)
val row = produce([use_in_b(r, FIRST_I64_USE_AT)]).set.rows[0]
step("identity fields are the view's")
expect(row.concrete_key).to_equal(view.semantic_key)
expect(row.template_id).to_equal(view.template_id)
expect(row.args_id).to_equal(view.args_id)
expect(row.arg_keys).to_equal([I64_KEY])
expect(row.param_kinds).to_equal([GENERIC_PARAM_KIND_TYPE])
expect(row.args_id).to_equal(generic_args_id_v1(row.param_kinds, row.arg_keys))
step("module and roots come from the request, symbol and guard root from the template entry")
expect(row.template_module).to_equal(TEMPLATE_MODULE)
expect(row.template_symbol).to_equal(box_template().symbol_id)
expect(row.template_symbol).to_equal("pkg.Box")
expect(row.constraint_root).to_equal(CONSTRAINT_ROOT)
expect(row.profile_digest).to_equal(PROFILE)
expect(row.active_guard_root).to_equal(box_template().active_guard_root)
step("the row passes the row check: its key is recomputed from these fields")
expect(needed_instance_row_check_v1(row).is_ok()).to_equal(true)
step("the companion round trip keeps every replay field")
val back = needed_instance_set_of_companion_v1([needed_instance_companion_section_v1(produce([use_in_b(r, FIRST_I64_USE_AT)]).set).unwrap()]).unwrap().rows[0]
expect(back.template_module).to_equal(TEMPLATE_MODULE)
expect(back.template_symbol).to_equal("pkg.Box")
expect(back.constraint_root).to_equal(CONSTRAINT_ROOT)
expect(back.profile_digest).to_equal(PROFILE)
expect(back.active_guard_root).to_equal(row.active_guard_root)
expect(back.param_kinds).to_equal(row.param_kinds)
```

</details>

#### uses that are not Concrete

#### an Unresolved use writes no row, marks the set incomplete and reports one diagnostic at its origin

- module B names Box<Any> from safe code at offset 20
- no row, Incomplete, and one diagnostic carrying the origin and the view's error
   - Exec capture: after_step
   - Evidence: execution result verified by 9 expected checks
   - Expected: production.set.rows.len() equals `NO_ROWS`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: d.reason equals `acquire_concrete_tldr_v1(r).error`
   - Expected: d.reason equals ``any` argument outside unsafe or script code at position 0`
   - Expected: d.origin.module_id equals `MODULE_B`
   - Expected: d.origin.span.start.value equals `TEXT_USE_AT`
   - Expected: d.origin.cause equals `GENERIC_NEED_CAUSE_CONSTRUCT`
   - Expected: d.origin.admission == GenericNeedAdmissionV1.Safe is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-5
step("module B names Box<Any> from safe code at offset 20")
val r = request(box_template(), [ANY_KEY])
val production = produce([use_in_b(r, TEXT_USE_AT)])
step("no row, Incomplete, and one diagnostic carrying the origin and the view's error")
expect(production.set.rows.len()).to_equal(NO_ROWS)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
val d = production.diagnostics[0]
expect(d.reason).to_equal(acquire_concrete_tldr_v1(r).error)
expect(d.reason).to_equal("`any` argument outside unsafe or script code at position 0")
expect(d.origin.module_id).to_equal(MODULE_B)
expect(d.origin.span.start.value).to_equal(TEXT_USE_AT)
expect(d.origin.cause).to_equal(GENERIC_NEED_CAUSE_CONSTRUCT)
expect(d.origin.admission == GenericNeedAdmissionV1.Safe).to_equal(true)
```

</details>

#### a mix keeps the Concrete rows and still marks the set incomplete

- module B uses Box<i64>, Box<U> and Box with two arguments
- one row for Box<i64>, Incomplete, one diagnostic for the arity mismatch
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: production.set.rows[0].concrete_key equals `acquire(box_template(), [I64_KEY]).semantic_key`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `arity mismatch: 1 parameter(s), 2 argument(s)`
   - Expected: production.diagnostics[0].origin.span.start.value equals `SECOND_I64_USE_AT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses Box<i64>, Box<U> and Box with two arguments")
val production = produce([
    use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT),
    use_in_b(request(box_template(), [OPEN_U_KEY]), TEXT_USE_AT),
    use_in_b(request(box_template(), [I64_KEY, TEXT_KEY]), SECOND_I64_USE_AT)])
step("one row for Box<i64>, Incomplete, one diagnostic for the arity mismatch")
expect(production.set.rows.len()).to_equal(ONE_ROW)
expect(production.set.rows[0].concrete_key).to_equal(acquire(box_template(), [I64_KEY]).semantic_key)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal("arity mismatch: 1 parameter(s), 2 argument(s)")
expect(production.diagnostics[0].origin.span.start.value).to_equal(SECOND_I64_USE_AT)
```

</details>

#### a module with no generic use writes a complete empty set

- module B has no use
- no row, Complete, and the digest of the empty complete set
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: production.set.rows.len() equals `NO_ROWS`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Complete is true
   - Expected: production.set.digest equals `needed_instance_set_digest_v1(no_rows, NeededInstanceCompletenessV1.Complete)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B has no use")
val none: [NeededInstanceUseV1] = []
val production = produce(none)
step("no row, Complete, and the digest of the empty complete set")
expect(production.set.rows.len()).to_equal(NO_ROWS)
expect(production.set.completeness == NeededInstanceCompletenessV1.Complete).to_equal(true)
val no_rows: [NeededInstanceV1] = []
expect(production.set.digest).to_equal(needed_instance_set_digest_v1(no_rows, NeededInstanceCompletenessV1.Complete))
```

</details>

#### refusals of the producer

#### a use that names no requesting module is refused with the origin rule

- Box<i64> used from an empty module id
- the whole production is refused
   - Text capture: after_step
   - Evidence: text output verified by 1 expected check
   - Expected: produce_needed_instance_set_v1([use_of(request(box_template(), [I64_KEY]), "", 1)]).unwrap_err() equals `origin names no module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Box<i64> used from an empty module id")
step("the whole production is refused")
expect(produce_needed_instance_set_v1([use_of(request(box_template(), [I64_KEY]), "", 1)]).unwrap_err()).to_equal("origin names no module")
```

</details>

#### two uses of pkg.sub.Box naming pkg.sub and its ancestor pkg give one row and one diagnostic

- module B uses pkg.sub.Box<i64> at 10 naming pkg.sub, and at 20 naming pkg
- the set is built: one row replaying from pkg.sub, one diagnostic at offset 20
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: production.set.rows[0].template_module equals `pkg.sub`
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `OWNER_ERROR`
   - Expected: production.diagnostics[0].origin.span.start.value equals `TEXT_USE_AT`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses pkg.sub.Box<i64> at 10 naming pkg.sub, and at 20 naming pkg")
val production = produce([
    use_in_b(request_in(sub_box_template(), [I64_KEY], "pkg.sub"), FIRST_I64_USE_AT),
    use_in_b(request_in(sub_box_template(), [I64_KEY], "pkg"), TEXT_USE_AT)])
step("the set is built: one row replaying from pkg.sub, one diagnostic at offset 20")
expect(production.set.rows.len()).to_equal(ONE_ROW)
expect(production.set.rows[0].template_module).to_equal("pkg.sub")
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal(OWNER_ERROR)
expect(production.diagnostics[0].origin.span.start.value).to_equal(TEXT_USE_AT)
```

</details>

#### a request whose template module does not own the symbol is a diagnostic, not a failed set

- module B uses Box<i64> at 10 naming template module pkg, and at 20 naming module other
- the owned use keeps its row; the other one is one diagnostic and the set is Incomplete
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: production.set.rows[0].template_module equals `TEMPLATE_MODULE`
   - Expected: production.set.completeness == NeededInstanceCompletenessV1.Incomplete is true
   - Expected: production.diagnostics.len() equals `ONE_DIAGNOSTIC`
   - Expected: production.diagnostics[0].reason equals `OWNER_ERROR`
- an empty template module is reported the same way
   - Expected: empty.set.rows.len() equals `NO_ROWS`
   - Expected: empty.diagnostics[0].reason equals `OWNER_ERROR`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses Box<i64> at 10 naming template module pkg, and at 20 naming module other")
val production = produce([
    use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT),
    use_in_b(request_in(box_template(), [I64_KEY], "other"), TEXT_USE_AT)])
step("the owned use keeps its row; the other one is one diagnostic and the set is Incomplete")
expect(production.set.rows.len()).to_equal(ONE_ROW)
expect(production.set.rows[0].template_module).to_equal(TEMPLATE_MODULE)
expect(production.set.completeness == NeededInstanceCompletenessV1.Incomplete).to_equal(true)
expect(production.diagnostics.len()).to_equal(ONE_DIAGNOSTIC)
expect(production.diagnostics[0].reason).to_equal(OWNER_ERROR)
step("an empty template module is reported the same way")
val empty = produce([use_in_b(request_in(box_template(), [I64_KEY], ""), FIRST_I64_USE_AT)])
expect(empty.set.rows.len()).to_equal(NO_ROWS)
expect(empty.diagnostics[0].reason).to_equal(OWNER_ERROR)
```

</details>

#### origins from safe and unsafe code

#### one key asked from safe and from unsafe code is one row with two origins

- module B uses Box<i64> from safe code at 10; module C uses it from an unsafe block at 20
- one row; its origins keep their modules and admissions
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: production.set.rows.len() equals `ONE_ROW`
   - Expected: origins.len() equals `TWO_ORIGINS`
   - Expected: origins[0].module_id equals `MODULE_B`
   - Expected: origins[0].admission == GenericNeedAdmissionV1.Safe is true
   - Expected: origins[1].module_id equals `UNSAFE_MODULE`
   - Expected: origins[1].admission == GenericNeedAdmissionV1.Unsafe is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("module B uses Box<i64> from safe code at 10; module C uses it from an unsafe block at 20")
val production = produce([
    use_in_b(request(box_template(), [I64_KEY]), FIRST_I64_USE_AT),
    use_of(request_from(box_template(), [I64_KEY], GenericNeedAdmissionV1.Unsafe), UNSAFE_MODULE, TEXT_USE_AT)])
step("one row; its origins keep their modules and admissions")
expect(production.set.rows.len()).to_equal(ONE_ROW)
val origins = production.set.rows[0].origins
expect(origins.len()).to_equal(TWO_ORIGINS)
expect(origins[0].module_id).to_equal(MODULE_B)
expect(origins[0].admission == GenericNeedAdmissionV1.Safe).to_equal(true)
expect(origins[1].module_id).to_equal(UNSAFE_MODULE)
expect(origins[1].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
```

</details>

#### Box<Any> from unsafe code is a row whose origin is unsafe

- module C uses Box<Any> inside an unsafe block
- the row holds the Any key and passes the row check because its only origin is unsafe
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: row.arg_keys equals `[ANY_KEY]`
   - Expected: row.origins[0].admission == GenericNeedAdmissionV1.Unsafe is true
   - Expected: needed_instance_row_check_v1(row).is_ok() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-CV-3
step("module C uses Box<Any> inside an unsafe block")
val production = produce([use_of(request_from(box_template(), [ANY_KEY], GenericNeedAdmissionV1.Unsafe), UNSAFE_MODULE, 1)])
step("the row holds the Any key and passes the row check because its only origin is unsafe")
val row = production.set.rows[0]
expect(row.arg_keys).to_equal([ANY_KEY])
expect(row.origins[0].admission == GenericNeedAdmissionV1.Unsafe).to_equal(true)
expect(needed_instance_row_check_v1(row).is_ok()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 85 |
| Active scenarios | 85 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/language/type_system/no_any_inference_plan.md (table S3-F0..F10, rows S3-F1 and S3-F2)`
- **Design:** `doc/05_design/compiler/cache/generic_instance_tldr_trace.md (sections 3, 4, 5, 9, 14)`
- **Research:** `doc/01_research/compiler/compile_speed/mono_instance_census_2026-10-19.md (instance census this stage serves)`


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-COMPILER`
- `REQ-CV-1`
- `REQ-CV-2`
- `REQ-CV-3`
- `REQ-CV-4`
- `REQ-CV-5`
- `REQ-CV-6`
- `REQ-CV-7`
- `REQ-CV-8`
- `REQ-CV-9`
- `REQ-CV-10`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `3119036cb7dd4c3243a0d2891808aa6e2f652affbd88b6ef02dbc5ee9267395f`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `3119036cb7dd4c3243a0d2891808aa6e2f652affbd88b6ef02dbc5ee9267395f`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `3119036cb7dd4c3243a0d2891808aa6e2f652affbd88b6ef02dbc5ee9267395f`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **98/100**; effective score: **98/100**; blockers: **0**.

SSpec documentization score: 98/100
source: 01_unit/compiler/30.types/generic_subst/generic_concrete_view_v1_spec.spl
mirror: doc/06_spec/01_unit/compiler/30.types/generic_subst/generic_concrete_view_v1_spec.md (current)
findings: 1 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/compiler/30.types/generic_subst/generic_concrete_view_v1_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: primary workflow
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
