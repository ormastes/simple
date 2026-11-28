# ast_pool_snapshot_spec

> Node-storage phase C (AST): a module's parsed AST is retained as one compact,

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# ast_pool_snapshot_spec

Node-storage phase C (AST): a module's parsed AST is retained as one compact,

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/02_integration/compiler/data/ast_pool_snapshot_spec.spl` |
| Updated | 2026-11-28 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Node-storage phase C (AST): a module's parsed AST is retained as one compact,
position-independent pool snapshot (the packed `.spab` bytes, in memory) and a
`ParserModule` is materialised from it right before HIR lowering. Readers are
the storage owners and the driver owners adopting the `compiler.ast` rule.
Design: doc/05_design/compiler/data/node_tree_storage.md section 7.1.
Category: Infrastructure.
## Operator workflow
systemd-run --user --scope -p MemoryMax=8G bin/simple test test/02_integration/compiler/data/ast_pool_snapshot_spec.spl
Each round-trip example prints one SNAPSHOT line per module (bytes per node,
parse / encode / materialise microseconds).
## Compatibility and limitations
Interpreter lane. The default stays the boxed tree; the snapshot is selected
only by a `compiler.ast` Layout rule (`column`).
## Verification guidance and troubleshooting
Equality is HIR codec byte-equality between the materialised module, the
fresh in-process parse and the production front-end cache hit of the same
parse (`build_module_from_flat_pool_blob` over the captured line blob), plus
pool re-dump equality after materialisation. Fresh and cache hit agree since
the interpolation sub-parse restores the module lexer
(doc/08_tracking/bug/fresh_parse_vs_cache_hit_span_divergence_2026-11-13.md).
Bytes per node count `AstPoolSnapshotV1.bytes` only; the retained parse source
(`AstPoolSnapshotV1.source`, 13-26 B per node on these modules) is extra unless
it is the same text the driver already holds.

## Scenarios

### AST pool snapshot (node storage phase C)

#### keeps the boxed tree by default and selects the snapshot only through a compiler.ast rule

- No rule: boxed tree, from the versioned default
   - Expected: ast_tree_storage_code_v1(ast_tree_storage_resolve_v1([]).unwrap()) equals `1)  # oracle: ast_tree_storage_code_v1 maps Boxed to code 1`
- SDN module rule for compiler.ast, layout column: pool snapshot
   - Expected: ast_tree_storage_code_v1(snap_mode) equals `2)  # oracle: ast_tree_storage_code_v1 maps PoolSnapshot to code 2`
- The narrow site row (the recommended key) selects only the module storage
   - Expected: ast_tree_storage_code_v1(ast_tree_storage_from_sdn_v1(site_rule, "build.sdn").unwrap()) equals `2)  # oracle: ast_tree_storage_code_v1 maps PoolSnapshot to code 2`
- A rule for another tree does not apply
   - Expected: ast_tree_storage_code_v1(other) equals `1)  # oracle: ast_tree_storage_code_v1 maps Boxed to code 1`
- A source class tag on the module view selects the snapshot too
   - Expected: ast_tree_storage_code_v1(ast_tree_storage_resolve_v1(source_tag("compiler.ast.Module")).unwrap()) equals `2)  # oracle: ast_tree_storage_code_v1 maps PoolSnapshot to code 2`
- An unsupported mechanism is an error naming the token, never a silent default
   - Expected: bad.is_err() is true
   - Expected: bad.unwrap_err() contains `sparse_hash`


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-04
step("No rule: boxed tree, from the versioned default")
expect(ast_tree_storage_code_v1(ast_tree_storage_resolve_v1([]).unwrap())).to_equal(1)  # oracle: ast_tree_storage_code_v1 maps Boxed to code 1
step("SDN module rule for compiler.ast, layout column: pool snapshot")
val snap_mode = ast_tree_storage_from_sdn_v1(sdn_rule("column", "compiler.ast"), "build.sdn").unwrap()
expect(ast_tree_storage_code_v1(snap_mode)).to_equal(2)  # oracle: ast_tree_storage_code_v1 maps PoolSnapshot to code 2
step("The narrow site row (the recommended key) selects only the module storage")
val site_rule = "data_policy:\n  rules:\n    ast_storage:\n      site: \"compiler.ast.Module.nodes\"\n      layout: column\n      pin: true\n"
expect(ast_tree_storage_code_v1(ast_tree_storage_from_sdn_v1(site_rule, "build.sdn").unwrap())).to_equal(2)  # oracle: ast_tree_storage_code_v1 maps PoolSnapshot to code 2
step("A rule for another tree does not apply")
val other = ast_tree_storage_from_sdn_v1(sdn_rule("column", "compiler.hir"), "build.sdn").unwrap()
expect(ast_tree_storage_code_v1(other)).to_equal(1)  # oracle: ast_tree_storage_code_v1 maps Boxed to code 1
step("A source class tag on the module view selects the snapshot too")
expect(ast_tree_storage_code_v1(ast_tree_storage_resolve_v1(source_tag("compiler.ast.Module")).unwrap())).to_equal(2)  # oracle: ast_tree_storage_code_v1 maps PoolSnapshot to code 2
step("An unsupported mechanism is an error naming the token, never a silent default")
val bad = ast_tree_storage_from_sdn_v1(sdn_rule("sparse_hash", "compiler.ast"), "build.sdn")
expect(bad.is_err()).to_equal(true)
expect(bad.unwrap_err().contains("sparse_hash")).to_equal(true)
```

</details>

#### materialises a ParserModule whose HIR equals the fresh parse and the cache-hit restore on real compiler files

- The fresh parse and the cache-hit restore lower identically
   - Expected: fresh_hir equals `oracle_hir`
   - Expected: snap.node_count > 0 is true
   - Expected: snap.bytes.len() > 0 is true
   - Expected: snap.digest.len() equals `64)  # oracle: the digest is a SHA-256 hex string, 64 characters`
   - Expected: built.is_ok() is true
- The pools restored from the snapshot re-dump to the snapshot's own lines
   - Expected: flat_pools_dump_all() equals `flat_packed_decode_lines_v1(snap.bytes, flat_pools_clear_chunks_v1())`
   - Expected: module.functions.len() equals `fresh.functions.len()`
   - Expected: hir_blob(module, path) equals `fresh_hir`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-25
for path in ROUNDTRIP_MODULES:
    val oracle_hir = cache_hit_hir(path)
    val (fresh, snap) = snapshot_of(path)
    val fresh_hir = hir_blob(fresh, path)
    step("The fresh parse and the cache-hit restore lower identically")
    expect(fresh_hir).to_equal(oracle_hir)
    expect(snap.node_count > 0).to_equal(true)
    expect(snap.bytes.len() > 0).to_equal(true)
    expect(snap.digest.len()).to_equal(64)  # oracle: the digest is a SHA-256 hex string, 64 characters
    val t0 = time_now_unix_micros()
    val built = ast_pool_snapshot_materialise_v1(snap)
    val materialise_us = time_now_unix_micros() - t0
    expect(built.is_ok()).to_equal(true)
    step("The pools restored from the snapshot re-dump to the snapshot's own lines")
    expect(flat_pools_dump_all()).to_equal(flat_packed_decode_lines_v1(snap.bytes, flat_pools_clear_chunks_v1()))
    val module = built.unwrap()
    expect(module.functions.len()).to_equal(fresh.functions.len())
    expect(hir_blob(module, path)).to_equal(fresh_hir)
    print "SNAPSHOT path={path} nodes={snap.node_count} bytes={snap.bytes.len()} bytes_per_node={snap.bytes.len() / snap.node_count} parse_us={snap.parse_us} encode_us={snap.encode_us} materialise_us={materialise_us}"
```

</details>

#### keeps a materialised module self-contained after another snapshot is materialised

- Snapshot two different compiler files and materialise the first one
- Materialise both snapshots and check the first module still lowers to its original HIR
   - Expected: hir_blob(module_a, path_a) equals `fresh_a_hir`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-25
step("Snapshot two different compiler files and materialise the first one")
val path_a = ROUNDTRIP_MODULES[0]
val path_b = ROUNDTRIP_MODULES[1]
val (fresh_a, snap_a) = snapshot_of(path_a)
val fresh_a_hir = hir_blob(fresh_a, path_a)
val (_fresh_b, snap_b) = snapshot_of(path_b)
step("Materialise both snapshots and check the first module still lowers to its original HIR")
val module_a = ast_pool_snapshot_materialise_v1(snap_a).unwrap()
val _module_b = ast_pool_snapshot_materialise_v1(snap_b).unwrap()
expect(hir_blob(module_a, path_a)).to_equal(fresh_a_hir)
```

</details>

#### refuses to materialise a snapshot over different source text

- Snapshot one compiler file, then tamper with the retained source text
- Materialise the tampered snapshot and check it is refused naming the source
   - Expected: refused.is_err() is true
   - Expected: refused.unwrap_err() contains `source`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-19
step("Snapshot one compiler file, then tamper with the retained source text")
val (_fresh, snap) = snapshot_of(ROUNDTRIP_MODULES[1])
val tampered = AstPoolSnapshotV1(module: snap.module, path: snap.path, source: snap.source + "\n# edit\n",
    source_key: snap.source_key, bytes: snap.bytes, node_count: snap.node_count, digest: snap.digest,
    parse_us: snap.parse_us, encode_us: snap.encode_us)
step("Materialise the tampered snapshot and check it is refused naming the source")
val refused = ast_pool_snapshot_materialise_v1(tampered)
expect(refused.is_err()).to_equal(true)
expect(refused.unwrap_err().contains("source")).to_equal(true)
```

</details>

#### publishes each module's snapshot once through a write-once phase cell

- Check an empty store has no entry for the module, then publish its snapshot
   - Expected: ast_snapshot_store_get_v1(store, snap.module).is_err() is true
- A second publish is refused and the first snapshot stays
   - Expected: again.is_err() is true
   - Expected: again.unwrap_err() contains `already published`
   - Expected: ast_snapshot_store_get_v1(published, snap.module).unwrap().digest equals `snap.digest`
- A HIR consumer awaiting the module reads the frozen digest
   - Expected: phase_await_outcome_code_v1(outcome) equals `2)  # oracle: phase_await_outcome_code_v1 maps Ready to code 2`
   - Expected: phase_await_value_v1(outcome) equals `snap.digest`
   - Expected: ast_snapshot_cell_key_v1(snap.module) equals `"ast:" + snap.module`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# REQ-ATTR-24
val (_fresh, snap) = snapshot_of(ROUNDTRIP_MODULES[1])
step("Check an empty store has no entry for the module, then publish its snapshot")
val store = ast_snapshot_store_new_v1()
expect(ast_snapshot_store_get_v1(store, snap.module).is_err()).to_equal(true)
val published = ast_snapshot_store_publish_v1(store, snap).unwrap()
step("A second publish is refused and the first snapshot stays")
val again = ast_snapshot_store_publish_v1(published, snap)
expect(again.is_err()).to_equal(true)
expect(again.unwrap_err().contains("already published")).to_equal(true)
expect(ast_snapshot_store_get_v1(published, snap.module).unwrap().digest).to_equal(snap.digest)
step("A HIR consumer awaiting the module reads the frozen digest")
val (_after, outcome) = ast_snapshot_store_await_v1(published, "hir:" + snap.module, snap.module).unwrap()
expect(phase_await_outcome_code_v1(outcome)).to_equal(2)  # oracle: phase_await_outcome_code_v1 maps Ready to code 2
expect(phase_await_value_v1(outcome)).to_equal(snap.digest)
expect(ast_snapshot_cell_key_v1(snap.module)).to_equal("ast:" + snap.module)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-ATTR-04`
- `REQ-ATTR-25`
- `REQ-ATTR-19`
- `REQ-ATTR-24`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `199e24da78c39d1a9f2a26f8a448ebfce2512709a4c707e6ec0742eb4ea6e375`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `199e24da78c39d1a9f2a26f8a448ebfce2512709a4c707e6ec0742eb4ea6e375`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `199e24da78c39d1a9f2a26f8a448ebfce2512709a4c707e6ec0742eb4ea6e375`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 02_integration/compiler/data/ast_pool_snapshot_spec.spl
mirror: doc/06_spec/02_integration/compiler/data/ast_pool_snapshot_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
02_integration/compiler/data/ast_pool_snapshot_spec.spl:89:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the boxed tree by default and selects the snapshot only through a compiler.ast rule' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_pool_snapshot_spec.spl:109:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'materialises a ParserModule whose HIR equals the fresh parse and the cache-hit restore on real compiler files' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
02_integration/compiler/data/ast_pool_snapshot_spec.spl:131:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps a materialised module self-contained after another snapshot is materialised' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/02_integration/compiler/data/ast_pool_snapshot_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
