# collection_site_attribute_spec

> Executable manual for the collection site attribute, for people who tune

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 18 | 18 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# collection_site_attribute_spec

Executable manual for the collection site attribute, for people who tune

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/collection_site_attribute_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable manual for the collection site attribute, for people who tune
adaptive collections and for owners of the frontend and of profile feedback.
`@collection_algorithm("auto", "parser.symbols")` names the algorithm and,
optionally, one stable site label. The site ID is what binds `.sprof`
collection feedback to a declaration, so it must survive harmless edits and
must reach HIR unchanged.
## Operator workflow
Run: `simple test test/01_unit/compiler/frontend/collection_site_attribute_spec.spl`.
## Compatibility and limitations
- Site IDs use the versioned `n1.` declaration hash: comments and
  insignificant whitespace are ignored. The Rust seed parser computes the
  same value, which `src/compiler_rust/parser/tests/collection_algorithm_attribute.rs`
  pins.
- A label replaces the hash. It is unique within its module.
- Profiles recorded before `n1.` do not bind any more (owner decision,
  2026-11-06).
- Plan: `doc/03_plan/compiler/data/adaptive_collections_profiling_switching_2026-09-16.md` §21 (C2).
## Verification guidance and troubleshooting
- A label missing from HIR means the parser rewrite or the flat-AST bridge
  dropped the site argument.
- A whitespace failure means the declaration hash went back to raw bytes.
- An accepted extra argument means attribute arguments are being dropped
  silently.

## Scenarios

### Collection site attribute

#### carries the site label from the declaration into HIR unchanged

- Write one adaptive set with an algorithm and a site label
- Lower the parsed declaration to HIR
- Read the site argument of the attributed wrapper in HIR
   - Expected: hir_site(lowered.kind) equals `ast://app/site_probe.spl/label/parser.symbols`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001 REQ-PSC-003
step("Write one adaptive set with an algorithm and a site label")
parser_init_with_path("@collection_algorithm(\"hash\", \"parser.symbols\")\nval symbols: AdaptiveTextSet = make_set()", "app/site_probe.spl")
val parsed = convert_flat_stmt(parse_statement())
expect(parser_has_errors()).to_be(false)
step("Lower the parsed declaration to HIR")
val span = Span.empty()
var lowering = HirLowering.new()
lowering.symbols.define("AdaptiveTextSet", SymbolKind.Struct, nil, span,
    Visibility.Private, false, Some("lib.nogc_sync_mut.src.collections.adaptive_text_set"))
val lowered = lowering.lower_hir_stmt(parsed)
step("Read the site argument of the attributed wrapper in HIR")
expect(hir_site(lowered.kind)).to_equal("ast://app/site_probe.spl/label/parser.symbols")
```

</details>

#### keeps the same site ID across a whitespace and comment edit of the declaration

- Parse one declaration with and without extra whitespace and a trailing comment, then compare site IDs
   - Expected: spaced equals `plain`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Parse one declaration with and without extra whitespace and a trailing comment, then compare site IDs")
val plain = local_site("fn main():\n    @collection_algorithm(\"auto\")\n    var hot = AdaptiveTextSet.new()\n")
val spaced = local_site("fn main():\n    @collection_algorithm(\"auto\")\n    var  hot  =  AdaptiveTextSet.new( )   # hot path\n")
expect(spaced).to_equal(plain)
expect(plain).to_contain("/main/local/hot#n1.")
```

</details>

#### ignores statements that follow the declaration

- Parse the declaration alone and followed by another statement, then compare site IDs
   - Expected: followed equals `alone`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Parse the declaration alone and followed by another statement, then compare site IDs")
val alone = local_site("fn main():\n    @collection_algorithm(\"auto\")\n    var hot = AdaptiveTextSet.new()\n")
val followed = local_site("fn main():\n    @collection_algorithm(\"auto\")\n    var hot = AdaptiveTextSet.new()\n    val other = 1\n")
expect(followed).to_equal(alone)
```

</details>

#### hashes the same text the Rust seed parser hashes for a public field

- Parse a public field and compare its site ID with the value the Rust seed parser pins
   - Expected: expr_get_str(expr_get_args(defaults[0])[2]) equals `ast://app/collection_probe.spl/Store/values#n1.5053061337019949519`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Parse a public field and compare its site ID with the value the Rust seed parser pins")
parser_init_with_path("class Store:\n    @collection_algorithm(\"ordered\")\n    pub values: AdaptiveTextSet = AdaptiveTextSet.new()\n", "app/collection_probe.spl")
parse_module_body()
expect(parser_has_errors()).to_be(false)
val defaults = decl_get_field_defaults(module_get_decls()[0])
# oracle: src/compiler_rust/parser/tests/collection_algorithm_attribute.rs public_field_site_matches_the_pure_simple_parser
expect(expr_get_str(expr_get_args(defaults[0])[2])).to_equal("ast://app/collection_probe.spl/Store/values#n1.5053061337019949519")
```

</details>

#### changes the site ID when a string inside the declaration changes

- Parse two declarations that differ only inside a string literal and compare their site IDs
   - Expected: a == b is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
step("Parse two declarations that differ only inside a string literal and compare their site IDs")
val a = local_site("fn main():\n    @collection_algorithm(\"auto\")\n    var hot: AdaptiveTextSet = make(\"a b\")\n")
val b = local_site("fn main():\n    @collection_algorithm(\"auto\")\n    var hot: AdaptiveTextSet = make(\"a  b\")\n")
expect(a == b).to_equal(false)
```

</details>

#### hashes a normalized declaration with a versioned prefix

- A raw string ending in a backslash does not swallow a later comment
   - Expected: parser_collection_declaration_hash("var p = r\"a\\\"  # c") equals `parser_collection_declaration_hash("var p = r"a\\"")`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-003
expect(parser_collection_declaration_hash("var  hot = x  # c")).to_equal(parser_collection_declaration_hash("var hot=x"))
expect(parser_collection_declaration_hash("var hot = x").starts_with("n1.")).to_equal(true)
expect(parser_collection_declaration_hash("var hot = ab") == parser_collection_declaration_hash("var hot = a b")).to_equal(false)
step("A raw string ending in a backslash does not swallow a later comment")
expect(parser_collection_declaration_hash("var p = r\"a\\\"  # c")).to_equal(parser_collection_declaration_hash("var p = r\"a\\\""))
```

</details>

#### labels a field site in the same module namespace

- Parse a labeled field and read its site argument
   - Expected: expr_get_str(expr_get_args(defaults[0])[2]) equals `ast://app/site_probe.spl/label/store.values`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Parse a labeled field and read its site argument")
parser_init_with_path("class Store:\n    @collection_algorithm(\"ordered\", \"store.values\")\n    values: AdaptiveTextSet = AdaptiveTextSet.new()\n", "app/site_probe.spl")
parse_module_body()
expect(parser_has_errors()).to_be(false)
val defaults = decl_get_field_defaults(module_get_decls()[0])
expect(expr_get_str(expr_get_args(defaults[0])[2])).to_equal("ast://app/site_probe.spl/label/store.values")
```

</details>

#### rejects a duplicate site label in one module

- Parse two locals that share one site label in the same module


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Parse two locals that share one site label in the same module")
parser_init_with_path("fn main():\n    @collection_algorithm(\"auto\", \"dup\")\n    var a = AdaptiveTextSet.new()\n    @collection_algorithm(\"auto\", \"dup\")\n    var b = AdaptiveTextSet.new()\n", "app/site_probe.spl")
parse_module_body()
expect(parser_first_error_get()).to_contain("duplicate collection site label")
```

</details>

#### shares one label namespace between fields and locals

- Parse a labeled field and a labeled local that share one label


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Parse a labeled field and a labeled local that share one label")
parser_init_with_path("class Store:\n    @collection_algorithm(\"auto\", \"dup\")\n    values: AdaptiveTextSet = AdaptiveTextSet.new()\nfn main():\n    @collection_algorithm(\"auto\", \"dup\")\n    var b = AdaptiveTextSet.new()\n", "app/site_probe.spl")
parse_module_body()
expect(parser_first_error_get()).to_contain("duplicate collection site label")
```

</details>

#### accepts a trailing comma after the label

- Parse an attribute with a trailing comma after the label


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Parse an attribute with a trailing comma after the label")
parser_init_with_path("fn main():\n    @collection_algorithm(\"auto\", \"t.c\",)\n    var hot = AdaptiveTextSet.new()\n", "app/site_probe.spl")
parse_module_body()
expect(parser_has_errors()).to_be(false)
```

</details>

#### rejects an unknown extra argument instead of dropping it

- Parse an attribute that carries a third argument


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Parse an attribute that carries a third argument")
parser_init("@collection_algorithm(\"auto\", \"site.a\", \"fast\")\nvar hot = AdaptiveTextSet.new()")
parse_statement()
expect(parser_first_error_get()).to_contain("at most one site label")
```

</details>

#### rejects a label that is not a plain dotted name

- Parse an attribute whose label contains a space


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-001
step("Parse an attribute whose label contains a space")
parser_init("@collection_algorithm(\"auto\", \"has space\")\nvar hot = AdaptiveTextSet.new()")
parse_statement()
expect(parser_first_error_get()).to_contain("site label must be a dotted name")
```

</details>

### Collection site policy

#### resolves a labeled source attribute and the equivalent SDN rule to the same policy digest

- Parse the attribute and turn its site and algorithm into a source rule
- Read the same pin from an SDN data_policy rule
- Resolve the policy for the same origin from each
   - Expected: from_source.choice.choice equals `hash`
   - Expected: from_source.canonical_policy_digest equals `from_sdn.canonical_policy_digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Parse the attribute and turn its site and algorithm into a source rule")
val (site, algorithm) = labeled_site_and_algorithm()
val source_rules = collection_source_rules_v1(site, algorithm, "app/site_probe.spl", 2, "app").unwrap()
step("Read the same pin from an SDN data_policy rule")
val sdn = "data_policy:\n    rules:\n        symbols:\n            site: \"ast://app/site_probe.spl/label/parser.symbols\"\n            algorithm: \"hash\"\n            pin: true\n"
val sdn_rules = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "app").unwrap()
step("Resolve the policy for the same origin from each")
val origin = labeled_origin(site)
val from_source = resolved_collection_policy_for_site_v1(origin, source_rules, "next_build").unwrap()
val from_sdn = resolved_collection_policy_for_site_v1(origin, sdn_rules, "next_build").unwrap()
expect(from_source.choice.choice).to_equal("hash")
expect(from_source.canonical_policy_digest).to_equal(from_sdn.canonical_policy_digest)
```

</details>

#### rejects a source pin that conflicts with an SDN pin for the same site

- Build a source pin and a conflicting SDN pin for one site and resolve both together


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Build a source pin and a conflicting SDN pin for one site and resolve both together")
val (site, algorithm) = labeled_site_and_algorithm()
val source_rules = collection_source_rules_v1(site, algorithm, "app/site_probe.spl", 2, "app").unwrap()
val sdn = "data_policy:\n    rules:\n        symbols:\n            site: \"ast://app/site_probe.spl/label/parser.symbols\"\n            algorithm: \"ordered\"\n            pin: true\n"
val sdn_rules = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "app").unwrap()
val result = resolved_collection_policy_for_site_v1(labeled_origin(site), source_rules + sdn_rules, "next_build")
match result:
    case Ok(_): expect("conflict accepted").to_equal("pin conflict")
    case Err(message): expect(message).to_contain("pin")
```

</details>

#### rejects a source pin that disagrees with a module-wide SDN pin

- Build a source pin and a module-wide SDN pin that names another algorithm, then resolve both
   - Expected: resolved_collection_policy_for_site_v1(labeled_origin(site), source_rules + sdn_rules, "next_build").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Build a source pin and a module-wide SDN pin that names another algorithm, then resolve both")
val (site, algorithm) = labeled_site_and_algorithm()
val source_rules = collection_source_rules_v1(site, algorithm, "app/site_probe.spl", 2, "app").unwrap()
val sdn = "data_policy:\n    rules:\n        whole_module:\n            module: \"app/site_probe.spl\"\n            algorithm: \"linear\"\n            pin: true\n"
val sdn_rules = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "app").unwrap()
expect(resolved_collection_policy_for_site_v1(labeled_origin(site), source_rules + sdn_rules, "next_build").is_err()).to_equal(true)
```

</details>

#### binds an unlabeled hash site the same way

- Parse an unlabeled attribute, build its origin and resolve the source rule
   - Expected: resolved_collection_policy_for_site_v1(origin, rules, "next_build").unwrap().choice.choice equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Parse an unlabeled attribute, build its origin and resolve the source rule")
parser_init_with_path("fn main():\n    @collection_algorithm(\"ordered\")\n    var plain = AdaptiveTextSet.new()\n", "app/site_probe.spl")
parse_module_body()
val args = expr_get_args(stmt_get_expr(decl_get_body(module_get_decls()[0])[0]))
val site = expr_get_str(args[2])
val origin = collection_origin_v1(site, "app/site_probe.spl", "main", "plain", CollectionCreationKind.Local,
    "var plain = AdaptiveTextSet.new()", collection_type_fingerprint_v1(COLLECTION_TYPE_ADAPTIVE_TEXT_SET, [])).unwrap()
val rules = collection_source_rules_v1(site, expr_get_str(args[1]), "app/site_probe.spl", 2, "app").unwrap()
expect(resolved_collection_policy_for_site_v1(origin, rules, "next_build").unwrap().choice.choice).to_equal("ordered")
```

</details>

#### ignores rules for other sites and lets an auto attribute follow a module rule

- Resolve an auto attribute against an unrelated site rule and a module default rule
   - Expected: policy.choice.choice equals `ordered`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Resolve an auto attribute against an unrelated site rule and a module default rule")
val (site, _) = labeled_site_and_algorithm()
val auto_rules = collection_source_rules_v1(site, "auto", "app/site_probe.spl", 2, "app").unwrap()
val sdn = "data_policy:\n    rules:\n        other:\n            site: \"ast://app/site_probe.spl/label/other\"\n            algorithm: \"linear\"\n            pin: true\n        module_default:\n            module: \"app/site_probe.spl\"\n            algorithm: \"ordered\"\n"
val sdn_rules = data_policy_rules_from_sdn_v1(sdn, "config/data_policy.sdn", "app").unwrap()
val policy = resolved_collection_policy_for_site_v1(labeled_origin(site), auto_rules + sdn_rules, "next_build").unwrap()
expect(policy.choice.choice).to_equal("ordered")
```

</details>

#### rejects an unknown algorithm in a source rule

- Build a source rule from an algorithm name that does not exist
   - Expected: collection_source_rules_v1("ast://app/x.spl/label/a", "fast", "app/x.spl", 1, "app").is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-005
step("Build a source rule from an algorithm name that does not exist")
expect(collection_source_rules_v1("ast://app/x.spl/label/a", "fast", "app/x.spl", 1, "app").is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 18 |
| Active scenarios | 18 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-001`
- `REQ-PSC-003`
- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `4bcbfde05eb83d8d4ea7b0edbc35ebf68db85a5d0c4e6a3b8de4e74e3427840b`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `4bcbfde05eb83d8d4ea7b0edbc35ebf68db85a5d0c4e6a3b8de4e74e3427840b`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `4bcbfde05eb83d8d4ea7b0edbc35ebf68db85a5d0c4e6a3b8de4e74e3427840b`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/frontend/collection_site_attribute_spec.spl
mirror: doc/06_spec/01_unit/compiler/frontend/collection_site_attribute_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/frontend/collection_site_attribute_spec.spl:73:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'carries the site label from the declaration into HIR unchanged' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/frontend/collection_site_attribute_spec.spl:88:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'keeps the same site ID across a whitespace and comment edit of the declaration' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/frontend/collection_site_attribute_spec.spl:96:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'ignores statements that follow the declaration' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/frontend/collection_site_attribute_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
