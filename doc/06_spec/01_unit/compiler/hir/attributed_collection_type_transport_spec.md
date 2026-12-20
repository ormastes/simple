# attributed_collection_type_transport_spec

> Executable spec of how parsed collection type annotations travel through the

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 15 | 15 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# attributed_collection_type_transport_spec

Executable spec of how parsed collection type annotations travel through the

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/hir/attributed_collection_type_transport_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Executable spec of how parsed collection type annotations travel through the
flat-pool parser cache and into HIR, for the frontend and HIR maintainers who
own `src/compiler/10.frontend/flat_ast_bridge.spl`, the flat pool codec and
the named-type registry in `compiler.core.types`. A declaration such as
`AdaptiveMap<i64, text>` must keep its key and payload arguments, nested
adaptive applications, callable arguments and import state across a
dump-and-restore of the parser pools, and corrupt snapshots must be refused
instead of being walked.

## Operator workflow
Run: `simple test test/01_unit/compiler/hir/attributed_collection_type_transport_spec.spl`
from the repository root. Scenarios parse real attribute syntax, snapshot the
flat pools with `flat_pools_dump_all`, reset the parser and restore with
`flat_pools_restore_all`; corruption scenarios forge registry rows through
`named_type_apply`, `option_generic_type_register`,
`named_generic_instance_register` and `function_type_register`.

## Compatibility and limitations
The spec pins the transport contract for the registry and codec version named
by `FLAT_POOL_CODEC_VERSION`; a stale snapshot is rejected by design. Forged
rows model a corrupt cache, not a normal compiler run. Generic key capability
and plan choice are out of scope here.

## Verification guidance and troubleshooting
A restore that returns false for a valid snapshot means the codec lost a
named, callable or imported type argument. A restore that returns true for a
forward reference, a self reference, a wrapper cycle or a noncanonical
imported name means the cycle and canonical-name guards were weakened and the
bridge could recurse without bound. A wrong argument count after restore names
the annotation whose key, payload or nested type was dropped.

## Scenarios

### attributed collection parsed type transport

#### rejects a corrupt pool cache with an indirect Option cycle before conversion

- Construct AdaptiveSet<Option<Self>> using a forged forward named argument
   - Expected: application equals `future_application`
   - Expected: flat_pools_restore_all(corrupted) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PSC-002 REQ-PSC-005
step("Construct AdaptiveSet<Option<Self>> using a forged forward named argument")
parser_init("")
val owner = named_type_register("AdaptiveSet", [], [])
val future_application = TYPE_NAMED_BASE + owner + 1
val cyclic_option = option_generic_type_register(future_application)
val application = named_type_apply("AdaptiveSet", [cyclic_option])
expect(application).to_equal(future_application)
val corrupted = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(corrupted)).to_equal(false)
```

</details>

#### roundtrips a callable nested in a named type argument

- Restore the callable parameter and return tags before converting the named type
   - Expected: parser_has_errors() is false
   - Expected: flat_pools_restore_all(snapshot) is true
   - Expected: type_.? is true
   - Expected: name equals `CallableBox`
   - Expected: args.len() equals `1)  # oracle: the annotation has exactly one generic argument`
   - Expected: parameters.len() equals `1)  # oracle: fn(i64) -> text has exactly one parameter`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Restore the callable parameter and return tags before converting the named type")
parser_init("val selected: CallableBox<fn(i64) -> text> = make_box()")
val parsed = parse_statement()
expect(parser_has_errors()).to_equal(false)
val snapshot = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(snapshot)).to_equal(true)
val statement = convert_flat_stmt(parsed)
match statement.kind:
    case StmtKind.Val(_, type_, _):
        expect(type_.?).to_equal(true)
        match type_.kind:
            case TypeKind.Named(name, args):
                expect(name).to_equal("CallableBox")
                expect(args.len()).to_equal(1)  # oracle: the annotation has exactly one generic argument
                match args[0].kind:
                    case TypeKind.Function(parameters, returned):
                        expect(parameters.len()).to_equal(1)  # oracle: fn(i64) -> text has exactly one parameter
                        match parameters[0].kind:
                            case TypeKind.Named(param_name, _): expect(param_name).to_equal("i64")
                            case _: expect("callable parameter lost").to_equal("i64")
                        match returned.kind:
                            case TypeKind.Named(return_name, _): expect(return_name).to_equal("text")
                            case _: expect("callable return lost").to_equal("text")
                    case _: expect("callable argument lost").to_equal("Function")
            case _: expect("named argument lost").to_equal("Named")
    case _: expect("declaration lost").to_equal("val")
```

</details>

#### rejects forward named references hidden in callable parameters and returns

- Reject a self-reference hidden in a callable return tag
   - Expected: return_application equals `return_future`
   - Expected: flat_pools_restore_all(bad_return) is false
- Reject a self-reference hidden in a callable parameter tag
   - Expected: param_application equals `param_future`
   - Expected: flat_pools_restore_all(bad_parameter) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject a self-reference hidden in a callable return tag")
parser_init("")
val return_owner = named_type_register("FunctionGraphReturn", [], [])
val return_future = TYPE_NAMED_BASE + return_owner + 1
val return_function = function_type_register([TYPE_I64], return_future)
val return_application = named_type_apply("FunctionGraphReturn", [return_function])
expect(return_application).to_equal(return_future)
val bad_return = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(bad_return)).to_equal(false)

step("Reject a self-reference hidden in a callable parameter tag")
parser_init("")
val param_owner = named_type_register("FunctionGraphParameter", [], [])
val param_future = TYPE_NAMED_BASE + param_owner + 1
val param_function = function_type_register([param_future], TYPE_I64)
val param_application = named_type_apply("FunctionGraphParameter", [param_function])
expect(param_application).to_equal(param_future)
val bad_parameter = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(bad_parameter)).to_equal(false)
```

</details>

#### shares canonical layout updates without modifying unrelated types

- Instantiate two key types and update their canonical owner once
   - Expected: named_type_fields(integers) equals `["current"]`
   - Expected: named_type_fields(strings) equals `["current"]`
   - Expected: named_type_field_type_tags(integers) equals `[TYPE_TEXT]`
   - Expected: named_type_fields(unrelated) equals `["untouched"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Instantiate two key types and update their canonical owner once")
parser_init("")
val owner = named_type_register("AdaptiveSet", ["old"], [TYPE_I64])
val unrelated = named_type_register("Unrelated", ["untouched"], [TYPE_TEXT])
val integers = named_type_apply("AdaptiveSet", [TYPE_I64]) - TYPE_NAMED_BASE
val strings = named_type_apply("AdaptiveSet", [TYPE_TEXT]) - TYPE_NAMED_BASE
named_type_update(owner, ["current"], [TYPE_TEXT])
expect(named_type_fields(integers)).to_equal(["current"])
expect(named_type_fields(strings)).to_equal(["current"])
expect(named_type_field_type_tags(integers)).to_equal([TYPE_TEXT])
expect(named_type_fields(unrelated)).to_equal(["untouched"])
```

</details>

#### rejects a corrupt wrapper-only cycle reached from an adaptive argument

- Prevent Option registry cycles from consuming unbounded bridge recursion
   - Expected: first equals `TYPE_OPTION_GENERIC_BASE`
   - Expected: second equals `TYPE_OPTION_GENERIC_BASE + 1`
   - Expected: flat_pools_restore_all(corrupted) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prevent Option registry cycles from consuming unbounded bridge recursion")
parser_init("")
# The first Option slot points to the next slot, which
# points back to the first. No named tag exposes this cycle directly.
val first = option_generic_type_register(TYPE_OPTION_GENERIC_BASE + 1)
val second = option_generic_type_register(first)
expect(first).to_equal(TYPE_OPTION_GENERIC_BASE)
expect(second).to_equal(TYPE_OPTION_GENERIC_BASE + 1)
val application = named_type_apply("AdaptiveSet", [first])
val corrupted = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(corrupted)).to_equal(false)
```

</details>

#### retains nested adaptive type applications and rejects stale codec snapshots

- Roundtrip a nested type while rejecting the previous schema before restoration
   - Expected: parser_has_errors() is false
   - Expected: flat_pools_restore_all(stale) is false
   - Expected: flat_pools_restore_all(snapshot) is true
   - Expected: type_.? is true
   - Expected: name equals `AdaptiveMap`
   - Expected: args.len() equals `2)  # oracle: AdaptiveMap carries two generic arguments, key and payload`
   - Expected: inner_name equals `AdaptiveSet`
   - Expected: inner_args.len() equals `1)  # oracle: AdaptiveSet<text> has exactly one generic argument`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Roundtrip a nested type while rejecting the previous schema before restoration")
parser_init("@collection_algorithm(\"auto\")\nval nested: AdaptiveMap<i64, AdaptiveSet<text>> = make_map()")
val parsed = parse_statement()
expect(parser_has_errors()).to_equal(false)
val snapshot = flat_pools_dump_all()
val stale = snapshot.replace(FLAT_POOL_CODEC_VERSION, "spl-flatpool-v6")
expect(flat_pools_restore_all(stale)).to_equal(false)
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(snapshot)).to_equal(true)
val statement = convert_flat_stmt(parsed)
match statement.kind:
    case StmtKind.Val(_, type_, _):
        expect(type_.?).to_equal(true)
        match type_.kind:
            case TypeKind.Named(name, args):
                expect(name).to_equal("AdaptiveMap")
                expect(args.len()).to_equal(2)  # oracle: AdaptiveMap carries two generic arguments, key and payload
                match args[1].kind:
                    case TypeKind.Named(inner_name, inner_args):
                        expect(inner_name).to_equal("AdaptiveSet")
                        expect(inner_args.len()).to_equal(1)  # oracle: AdaptiveSet<text> has exactly one generic argument
                        match inner_args[0].kind:
                            case TypeKind.Named(key, _): expect(key).to_equal("text")
                            case _: expect("nested key lost").to_equal("text")
                    case _: expect("nested type lost").to_equal("AdaptiveSet")
            case _: expect("outer type lost").to_equal("AdaptiveMap")
    case _: expect("declaration lost").to_equal("val")
```

</details>

#### roundtrips imported AdaptiveMap arguments through the instance registry

- Parse an explicitly imported generic collection type and cache its registry
   - Expected: parser_has_errors() is false
   - Expected: flat_pools_restore_all(snapshot) is true
   - Expected: type_.? is true
   - Expected: name equals `AdaptiveMap`
   - Expected: args.len() equals `2)  # oracle: AdaptiveMap carries two generic arguments, key and payload`


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse an explicitly imported generic collection type and cache its registry")
val source = "val selected: AdaptiveMap<i64, text> = make_map()"
parser_init(source)
parser_note_use_import("AdaptiveMap", [], false)
val parsed = parse_statement()
expect(parser_has_errors()).to_equal(false)
val snapshot = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(snapshot)).to_equal(true)
val statement = convert_flat_stmt(parsed)
match statement.kind:
    case StmtKind.Val(_, type_, _):
        expect(type_.?).to_equal(true)
        match type_.kind:
            case TypeKind.Named(name, args):
                expect(name).to_equal("AdaptiveMap")
                expect(args.len()).to_equal(2)  # oracle: AdaptiveMap carries two generic arguments, key and payload
                match args[0].kind:
                    case TypeKind.Named(key, _): expect(key).to_equal("i64")
                    case _: expect("imported key lost").to_equal("i64")
                match args[1].kind:
                    case TypeKind.Named(value, _): expect(value).to_equal("text")
                    case _: expect("imported payload lost").to_equal("text")
            case _: expect("imported type metadata lost").to_equal("AdaptiveMap")
    case _: expect("imported declaration lost").to_equal("val")
```

</details>

#### rejects an imported generic forward type argument

- Forge a valid-range imported registry row that points forward
   - Expected: flat_pools_restore_all(snapshot) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Forge a valid-range imported registry row that points forward")
parser_init("")
val owner = named_type_register("ImportedForwardOwner", [], [])
val future = TYPE_NAMED_BASE + owner + 2
named_generic_instance_register("ImportedForward", [future])
named_type_register("ImportedForwardTarget", [], [])
val snapshot = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(snapshot)).to_equal(false)
```

</details>

#### rejects an imported generic self type argument

- Forge an imported instance whose argument points back to itself
   - Expected: flat_pools_restore_all(snapshot) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Forge an imported instance whose argument points back to itself")
parser_init("")
val owner = named_type_register("ImportedSelfOwner", [], [])
val self_tag = TYPE_NAMED_BASE + owner + 1
named_generic_instance_register("ImportedSelf", [self_tag])
val snapshot = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(snapshot)).to_equal(false)
```

</details>

#### rejects an imported generic cycle through an Option wrapper

- Make an Option argument lead back to its imported instance
   - Expected: flat_pools_restore_all(snapshot) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Make an Option argument lead back to its imported instance")
parser_init("")
val owner = named_type_register("ImportedCycleOwner", [], [])
val self_tag = TYPE_NAMED_BASE + owner + 1
val wrapped_self = option_generic_type_register(self_tag)
named_generic_instance_register("ImportedCycle", [wrapped_self])
val snapshot = flat_pools_dump_all()
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(snapshot)).to_equal(false)
```

</details>

#### rejects an imported registry row with a noncanonical name

- Change the synthetic owner name while preserving its registry metadata
   - Expected: forged == snapshot is false
   - Expected: flat_pools_restore_all(forged) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Change the synthetic owner name while preserving its registry metadata")
parser_init("")
named_generic_instance_register("ImportedCanonical", [TYPE_I64])
val snapshot = flat_pools_dump_all()
val forged = snapshot.replace("ImportedCanonical<", "WrongCanonical<")
expect(forged == snapshot).to_equal(false)
parser_init("val unrelated = 1")
expect(flat_pools_restore_all(forged)).to_equal(false)
```

</details>

#### retains a generic immutable declaration through parser cache restoration

- Parse the real attribute syntax and roundtrip the complete flat arena


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse the real attribute syntax and roundtrip the complete flat arena")
expect_map_annotation("@collection_algorithm(\"hash\")\nval selected: AdaptiveMap<i64, text> = make_map()")
```

</details>

#### retains a generic mutable declaration through parser cache restoration

- Preserve generic key and payload types independently of declaration mutability


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve generic key and payload types independently of declaration mutability")
expect_map_annotation("@collection_algorithm(\"ordered\")\nvar selected: AdaptiveMap<i64, text> = make_map()")
```

</details>

#### rejects a parsed declaration whose factory returns another payload type

- Lower actual parsed attribute syntax against a resolved factory signature
   - Expected: parser_has_errors() is false
   - Expected: lowering.errors.len() equals `1)  # oracle: the single payload mismatch yields exactly one HIR diagnostic`
   - Expected: receiver.has_type_ is true
   - Expected: method equals `attributed_at_site`
   - Expected: args.len() equals `3)  # oracle: attributed_at_site wraps source, algorithm and site label`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower actual parsed attribute syntax against a resolved factory signature")
parser_init("@collection_algorithm(\"hash\")\nval selected: AdaptiveMap<i64, text> = make_map()")
val parsed = convert_flat_stmt(parse_statement())
expect(parser_has_errors()).to_equal(false)
val span = Span.empty()
var lowering = HirLowering.new()
val map_id = lowering.symbols.define("AdaptiveMap", SymbolKind.Struct, nil,
    span, Visibility.Private, false, Some("lib.nogc_sync_mut.src.collections.adaptive_map"))
val integer = HirType(kind: HirTypeKind.Int(64, true), span: span)
val returned = HirType(kind: HirTypeKind.Named(map_id, [integer, integer]), span: span)
lowering.symbols.define("make_map", SymbolKind.Function,
    HirType(kind: HirTypeKind.Function([], returned, []), span: span),
    span, Visibility.Private, false, nil)
val lowered = lowering.lower_hir_stmt(parsed)
expect(lowering.errors.len()).to_equal(1)  # oracle: the single payload mismatch yields exactly one HIR diagnostic
expect(lowering.diagnostic_messages[0]).to_contain("generic arguments do not match AdaptiveMap")
match lowered.kind:
    case HirStmtKind.Let(_, _, initializer):
        match initializer.kind:
            case HirExprKind.MethodCall(receiver, method, args, _):
                expect(receiver.has_type_).to_equal(true)
                expect(method).to_equal("attributed_at_site")
                expect(args.len()).to_equal(3)  # oracle: attributed_at_site wraps source, algorithm and site label
                match receiver.type_.kind:
                    case HirTypeKind.Named(_, parameters): expect(parameters.len()).to_equal(2)  # oracle: AdaptiveMap receiver keeps its key and payload arguments
                    case _: expect("receiver type lost").to_equal("Named")
            case _: expect("initializer changed").to_equal("MethodCall")
    case _: expect("declaration changed").to_equal("Let")
```

</details>

### parser import state cache transport

#### restores whether List denotes an imported type before parsing resumes

- Snapshot identical tokens with and without an imported List owner
   - Expected: imported_snapshot == builtin_snapshot is false
- Restore the imported owner across a parser reset and parse its annotation
   - Expected: flat_pools_restore_all(imported_snapshot) is true
   - Expected: parser_has_errors() is false
   - Expected: type_.? is true
   - Expected: name equals `List`
   - Expected: args.len() equals `1)  # oracle: the annotation has exactly one generic argument`
- Restoring the unimported snapshot clears the prior file's import flag
   - Expected: flat_pools_restore_all(builtin_snapshot) is true
   - Expected: flat_pools_dump_all() equals `builtin_snapshot`


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Snapshot identical tokens with and without an imported List owner")
val source = "val selected: List<i64> = make_list()"
parser_init(source)
val builtin_snapshot = flat_pools_dump_all()
parser_note_use_import("collections", ["List"], false)
val imported_snapshot = flat_pools_dump_all()
expect(imported_snapshot == builtin_snapshot).to_equal(false)
step("Restore the imported owner across a parser reset and parse its annotation")
parser_init(source)
expect(flat_pools_restore_all(imported_snapshot)).to_equal(true)
val parsed = parse_statement()
expect(parser_has_errors()).to_equal(false)
val statement = convert_flat_stmt(parsed)
match statement.kind:
    case StmtKind.Val(_, type_, _):
        expect(type_.?).to_equal(true)
        match type_.kind:
            case TypeKind.Named(name, args):
                expect(name).to_equal("List")
                expect(args.len()).to_equal(1)  # oracle: the annotation has exactly one generic argument
            case _: expect("imported List owner lost").to_equal("List")
    case _: expect("declaration lost").to_equal("val")
step("Restoring the unimported snapshot clears the prior file's import flag")
parser_init(source)
parser_note_use_import("collections", ["List"], false)
expect(flat_pools_restore_all(builtin_snapshot)).to_equal(true)
expect(flat_pools_dump_all()).to_equal(builtin_snapshot)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 15 |
| Active scenarios | 15 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-PSC-002`
- `REQ-PSC-005`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `6c811a6e4eb79bae2a5390095884dc4d95c51c06e5c223343ceb8efc0aa71f07`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `6c811a6e4eb79bae2a5390095884dc4d95c51c06e5c223343ceb8efc0aa71f07`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `6c811a6e4eb79bae2a5390095884dc4d95c51c06e5c223343ceb8efc0aa71f07`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **93/100**; effective score: **93/100**; blockers: **0**.

SSpec documentization score: 93/100
source: 01_unit/compiler/hir/attributed_collection_type_transport_spec.spl
mirror: doc/06_spec/01_unit/compiler/hir/attributed_collection_type_transport_spec.md (current)
findings: 4 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=70 coverage=100 maintainability=80
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
01_unit/compiler/hir/attributed_collection_type_transport_spec.spl:84:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects a corrupt pool cache with an indirect Option cycle before conversion' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/hir/attributed_collection_type_transport_spec.spl:97:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'roundtrips a callable nested in a named type argument' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
01_unit/compiler/hir/attributed_collection_type_transport_spec.spl:126:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'rejects forward named references hidden in callable parameters and returns' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/01_unit/compiler/hir/attributed_collection_type_transport_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: assumptions/preconditions, evidence
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
