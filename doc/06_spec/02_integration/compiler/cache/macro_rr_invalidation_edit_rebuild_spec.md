# Macro RR invalidation: edit then rebuild

> Purpose: drive the macro reverse-reference invalidation matrix over a real

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Macro RR invalidation: edit then rebuild

Purpose: drive the macro reverse-reference invalidation matrix over a real

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl` |
| Updated | 2026-11-30 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: drive the macro reverse-reference invalidation matrix over a real
companion fixture tree and a real schema-2 receipt: each edit kind must
invalidate exactly the expected sources. Audience: compiler cache engineers.

## Operator workflow

1. Run `bin/simple test test/02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl --mode=interpreter`.
2. Every scenario must pass; a failure is over- or under-invalidation for that edit kind.

## Compatibility and limitations

Writes fixtures under `build/test_tmp/`. The concurrency scenario models two
sequential publishers; native concurrency qualification is out of scope.
Acceptance remains in development. The owner modules exist. Recorded P1 diagnostic
partitions executed all ten extracted case bodies: two passed and eight failed.
The original full-file run timed out; native qualification remains pending.

## Scenarios

### macro RR edit then rebuild

#### invalidates the sites and the nested definer for a twice body edit

_Requirements: `REQ-MACRO-RR-001`_

- Edit only the body of twice; quad in nested.spl expands twice
   - Expected: fx.receipt.valid is true
   - Expected: affected.sources does not contain `fx.site_c`
   - Expected: affected.sources does not contain `fx.unrelated`
   - Expected: affected.sources does not contain `fx.importer_of_a`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Edit only the body of twice; quad in nested.spl expands twice")
val fx = setup_macro_rr_scope_v1()
expect(fx.receipt.valid).to_equal(true)
expect(edit_source_v1(fx.provider, provider_text_v1().replace("x + x + helper_value()",
    "x * 2 + helper_value()"))).to_equal(true)
val affected = check_affected_v1(fx, fx.provider, [fx.nested, fx.site_a, fx.site_b].sorted())
expect(affected.sources.contains(fx.site_c)).to_equal(false)
expect(affected.sources.contains(fx.unrelated)).to_equal(false)
expect(affected.sources.contains(fx.importer_of_a)).to_equal(false)
```

</details>

#### stops a helper body edit at the helper interface and propagates a signature edit

_Requirements: `REQ-MACRO-RR-002`_

- Body-only helper edit: interface digest equal, macro affected set exact-empty
   - Expected: edit_source_v1(fx.helper, body_edit) is true
   - Expected: interface_digest_of_source(body_edit) equals `interface_digest_of_source(original)`
- Signature edit changes the helper interface digest (deps_iface path)


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Body-only helper edit: interface digest equal, macro affected set exact-empty")
val fx = setup_macro_rr_scope_v1()
val original = file_read(fx.helper)
val body_edit = "pub fn helper_value() -> i64:\n    2\n"
expect(edit_source_v1(fx.helper, body_edit)).to_equal(true)
expect(interface_digest_of_source(body_edit)).to_equal(interface_digest_of_source(original))
check_affected_v1(fx, fx.helper, [])
step("Signature edit changes the helper interface digest (deps_iface path)")
val signature_edit = "pub fn helper_value(scale: i64) -> i64:\n    scale\n"
expect(interface_digest_of_source(signature_edit) == interface_digest_of_source(original))
    .to_equal(false)
```

</details>

#### rebuilds only the site for an expansion argument edit

_Requirements: `REQ-MACRO-RR-003`_

- twice!(1) becomes twice!(5)
   - Expected: after.fresh is true
   - Expected: after.input_root.root == before.input_root.root is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("twice!(1) becomes twice!(5)")
val fx = setup_macro_rr_scope_v1()
val before = macro_rr_module_state_v1(fx.site_a, fx.tldr)
expect(edit_source_v1(fx.site_a, file_read(fx.site_a).replace("twice!(1)", "twice!(5)")))
    .to_equal(true)
check_affected_v1(fx, fx.site_a, [])
val after = macro_rr_module_state_v1(fx.site_a, fx.tldr)
expect(after.fresh).to_equal(true)
expect(after.input_root.root == before.input_root.root).to_equal(false)
```

</details>

#### changes the effect surface for a generated public member but not for a body edit

_Requirements: `REQ-MACRO-RR-004`_

- Generated members are not reachable from contract source text here; assert on hand-built def tables
- A real body-only edit leaves the provider's effect surface unchanged
   - Expected: edit_source_v1(fx.provider, provider_text_v1().replace("x - 1", "x - 2")) is true
   - Expected: after.effect_surface equals `before.effect_surface`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Generated members are not reachable from contract source text here; assert on hand-built def tables")
val base = MacroDefinitionTableV1(schema: 1, module_id: "pkg.provider",
    entries: [surface_entry_v1("twice", "surface-1", [])])
val grown = MacroDefinitionTableV1(schema: 1, module_id: "pkg.provider",
    entries: [surface_entry_v1("twice", "surface-2", ["gen_twice"])])
expect(macro_effect_surface_v1(grown, ["gen_twice"]) == macro_effect_surface_v1(base, []))
    .to_equal(false)
step("A real body-only edit leaves the provider's effect surface unchanged")
val fx = setup_macro_rr_scope_v1()
val before = macro_rr_module_state_v1(fx.provider, fx.tldr)
expect(edit_source_v1(fx.provider, provider_text_v1().replace("x - 1", "x - 2"))).to_equal(true)
val after = macro_rr_module_state_refresh_v1(fx.provider, fx.tldr)
expect(after.effect_surface).to_equal(before.effect_surface)
```

</details>

#### invalidates old-name consumers on rename and records the site's absence

_Requirements: `REQ-MACRO-RR-005`_

- Rename twice to thrice in provider.spl
   - Expected: changed.name_subjects equals `["macro-name:thrice", "macro-name:twice"]`
- After re-emitting site_a its use is unresolved with an absence witness
   - Expected: site.uses.len() equals `1`
   - Expected: macro_use_status_tag_v1(site.uses[0].status) equals `unresolved`
   - Expected: site.uses[0].has_absence_witness is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Rename twice to thrice in provider.spl")
val fx = setup_macro_rr_scope_v1()
expect(edit_source_v1(fx.provider, provider_text_v1().replace("macro twice", "macro thrice")))
    .to_equal(true)
val changed = macro_rr_changed_subjects_for_path_v1(fx.provider, "modified", fx.tldr,
    recorded_hash_v1(fx, fx.provider))
expect(changed.name_subjects).to_equal(["macro-name:thrice", "macro-name:twice"])
val inventory = macro_rr_inventory_v1(fx.all, fx.tldr)
val affected = macro_rr_affected_sources_v1(fx.receipt, changed, inventory, fx.all)
expect(affected.sources).to_contain(fx.site_a)
expect(affected.sources).to_contain(fx.site_b)
step("After re-emitting site_a its use is unresolved with an absence witness")
val site = macro_rr_module_state_refresh_v1(fx.site_a, fx.tldr)
expect(site.uses.len()).to_equal(1)
expect(macro_use_status_tag_v1(site.uses[0].status)).to_equal("unresolved")
expect(site.uses[0].has_absence_witness).to_equal(true)
```

</details>

#### invalidates only quad's site for a nested definition body edit

_Requirements: `REQ-MACRO-RR-006`_

- Edit quad's body; twice and other are untouched


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Edit quad's body; twice and other are untouched")
val fx = setup_macro_rr_scope_v1()
expect(edit_source_v1(fx.nested, nested_text_v1().replace("twice!(x) + twice!(x)",
    "twice!(twice!(x))"))).to_equal(true)
check_affected_v1(fx, fx.nested, [fx.site_b])
```

</details>

#### reports exact-empty for an unrelated edit

_Requirements: `REQ-MACRO-RR-007`_

- Edit a macro-free body; no incremental BuildCache is involved at this layer
   - Expected: edit_source_v1(fx.unrelated, "fn lonely() -> i64:\n    8\n") is true
   - Expected: changed.complete is true
   - Expected: changed.definition_subjects equals `[]`
   - Expected: changed.name_subjects equals `[]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Edit a macro-free body; no incremental BuildCache is involved at this layer")
val fx = setup_macro_rr_scope_v1()
expect(edit_source_v1(fx.unrelated, "fn lonely() -> i64:\n    8\n")).to_equal(true)
val changed = macro_rr_changed_subjects_for_path_v1(fx.unrelated, "modified", fx.tldr,
    recorded_hash_v1(fx, fx.unrelated))
expect(changed.complete).to_equal(true)
expect(changed.definition_subjects).to_equal([])
expect(changed.name_subjects).to_equal([])
check_affected_v1(fx, fx.unrelated, [])
```

</details>

#### never exposes a mixed receipt across two sequential publishers

_Requirements: `REQ-MACRO-RR-008`_

- Publish G1 then G2 to one cache path and read the current generation
   - Expected: reverse_reference_publish_generation_v1(cache_path, g1) is true
   - Expected: reverse_reference_publish_generation_v1(cache_path, g2) is true
   - Expected: current.valid is true
   - Expected: reverse_reference_receipt_digest_v1(receipt) equals `reverse_reference_receipt_digest_v1(g2)`
   - Expected: receipt.root_generation equals `root-g2`
- A truncated encoding never decodes as valid
   - Expected: truncated.valid is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish G1 then G2 to one cache path and read the current generation")
val fx = setup_macro_rr_scope_v1()
val cache_path = fx.root + "/build_cache.sdn"
val g1 = receipt_from_facts_v1(fx.facts, "owner-g1", "root-g1")
val g2 = receipt_from_facts_v1(fx.facts, "owner-g2", "root-g2")
expect(reverse_reference_publish_generation_v1(cache_path, g1)).to_equal(true)
expect(reverse_reference_publish_generation_v1(cache_path, g2)).to_equal(true)
val current = reverse_reference_read_current_v1(cache_path)
expect(current.valid).to_equal(true)
if val receipt = current.receipt:
    expect(reverse_reference_receipt_digest_v1(receipt)).to_equal(reverse_reference_receipt_digest_v1(g2))
    expect(receipt.root_generation).to_equal("root-g2")
step("A truncated encoding never decodes as valid")
val encoded = reverse_reference_receipt_encode_v1(g2)
val truncated = reverse_reference_receipt_decode_v1(encoded.substring(0, encoded.len() / 2))
expect(truncated.valid).to_equal(false)
```

</details>

#### fails closed when a site companion is corrupt

_Requirements: `REQ-MACRO-RR-009`_

- Overwrite site_a's companion with garbage
   - Expected: file_write(module_tldr_companion_path_v1(fx.tldr, fx.site_a), "corrupt\n") is true
   - Expected: inventory.complete is false
   - Expected: affected.exact is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Overwrite site_a's companion with garbage")
val fx = setup_macro_rr_scope_v1()
expect(file_write(module_tldr_companion_path_v1(fx.tldr, fx.site_a), "corrupt\n")).to_equal(true)
val inventory = macro_rr_inventory_v1(fx.all, fx.tldr)
expect(inventory.complete).to_equal(false)
expect(edit_source_v1(fx.provider, provider_text_v1().replace("x + x + helper_value()",
    "x * 3 + helper_value()"))).to_equal(true)
val changed = macro_rr_changed_subjects_for_path_v1(fx.provider, "modified", fx.tldr,
    recorded_hash_v1(fx, fx.provider))
val affected = macro_rr_affected_sources_v1(fx.receipt, changed,
    macro_rr_inventory_v1(fx.all, fx.tldr), fx.all)
expect(affected.exact).to_equal(false)
```

</details>

#### round trips a schema 2 receipt and matches the v2 semantic consumer count

_Requirements: `REQ-MACRO-RR-010`_

- The legacy receipt is schema 2 and binds macro-def:<id> subjects
   - Expected: fx.receipt.valid is true
   - Expected: schema equals `2`
   - Expected: legacy.exact is true
- v2 projects only expansion uses; the nested definer edge is legacy-only, so compare use-site consumers
   - Expected: built.ok is true
   - Expected: semantic_users.len() equals `legacy_use_sites.len()`
   - Expected: legacy_use_sites equals `[fx.site_a]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("The legacy receipt is schema 2 and binds macro-def:<id> subjects")
val fx = setup_macro_rr_scope_v1()
expect(fx.receipt.valid).to_equal(true)
var schema = 0
if val receipt = fx.receipt.receipt:
    schema = receipt.schema_version
expect(schema).to_equal(2)
val provider_state = macro_rr_module_state_v1(fx.provider, fx.tldr)
var twice_id = ""
for def in provider_state.defs:
    if def.macro_name == "twice": twice_id = def.def_id
val legacy = reverse_reference_consumers_v1(fx.receipt, "macro-def:" + twice_id,
    "macro-definition-consumer")
expect(legacy.exact).to_equal(true)
step("v2 projects only expansion uses; the nested definer edge is legacy-only, so compare use-site consumers")
var legacy_use_sites: [text] = []
for consumer in legacy.consumers:
    if consumer != fx.nested: legacy_use_sites.push(consumer)
var manifests: [SealedForwardManifestV2] = []
for path in fx.all:
    val state = macro_rr_module_state_v1(path, fx.tldr)
    for use in state.uses:
        val manifest = macro_use_forward_read_manifest_v1(use, macro_content_digest_v1("profile"))
        manifests.push(SealedForwardManifestV2(
            consumer_identity: semantic_query_key_canonical_v1(manifest.consumer),
            sealed: true, manifest: manifest))
val built = reverse_reference_project_generation_v2("fixture-owner", "fixture-root",
    manifests, ReverseReferenceReceiptReadV1(valid: false, reason: "missing-generation",
        receipt: fx.receipt.receipt))
expect(built.ok).to_equal(true)
var semantic_users: [text] = []
if val semantic = built.receipt:
    for projection in semantic.projections:
        if projection.key.projection_kind == "macro-definition-consumer" and
                projection.key.subject_identity.contains(twice_id) and
                not semantic_users.contains(projection.consumer_identity):
            semantic_users.push(projection.consumer_identity)
expect(semantic_users.len()).to_equal(legacy_use_sites.len())
expect(legacy_use_sites).to_equal([fx.site_a])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-INTEGRATION`
- `REQ-MACRO-RR-001`
- `REQ-MACRO-RR-002`
- `REQ-MACRO-RR-003`
- `REQ-MACRO-RR-004`
- `REQ-MACRO-RR-005`
- `REQ-MACRO-RR-006`
- `REQ-MACRO-RR-007`
- `REQ-MACRO-RR-008`
- `REQ-MACRO-RR-009`
- `REQ-MACRO-RR-010`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `994855613e0386183f2a81c74dd588371879a9a6452500917ccea994f8598e25`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `994855613e0386183f2a81c74dd588371879a9a6452500917ccea994f8598e25`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `994855613e0386183f2a81c74dd588371879a9a6452500917ccea994f8598e25`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **81/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: 02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl
mirror: doc/06_spec/02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.md (current)
findings: 8 blockers: 1
  narrative=100 structure=100 oracle=80
  traceability=60 evidence=70 coverage=100 maintainability=60
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=81; blocker cap makes effective=49
02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl:1:1: advice SSDOC-MNT-007 [maintainability] (-10): research, plan, architecture, or design metadata links are incomplete
  why: Reviewers need selected lifecycle evidence, not inferred project state.
  improve: Link the selected lifecycle artifacts or configure a reasoned scope suppression.
02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-20): 2 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl:1:1: blocker SSDOC-TRC-003 [traceability] (-40): 11 declared requirement(s) have no scenario binding
  why: A requirement list without scenario evidence is inventory, not traceability.
  improve: Bind the stable requirement ID inside its executable scenario or explicit blocked case.
02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl:174:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'invalidates the sites and the nested definer for a twice body edit' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl:186:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'stops a helper body edit at the helper interface and propagates a signature edit' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.spl:200:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rebuilds only the site for an expansion argument edit' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/compiler/cache/macro_rr_invalidation_edit_rebuild_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, evidence, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
