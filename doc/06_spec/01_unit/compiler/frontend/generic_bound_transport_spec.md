# Generic Bound Transport Specification

> Tests covering canonical generic bound transport, const generic parameter transport, const generic parameters fail closed.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 21 | 21 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Generic Bound Transport Specification

## Scenarios

### canonical generic bound transport

#### retains inline and where constraints on their declared binder

- Parse two parameters with inline plus where conjunctions
   - Expected: params.len() equals `2`
   - Expected: params[0].name equals `T`
   - Expected: params[0].bounds.len() equals `0`
   - Expected: params[1].name equals `U`
   - Expected: params[1].bounds.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse two parameters with inline plus where conjunctions")
val parsed = bound_transport_parse("fn choose<T, U: First>(a: T, b: U) -> U where U: Second + Third:\n    b\n")
expect(parsed.functions.contains_key("choose")).to_be(true)
val params = parsed.functions["choose"].type_params
expect(params.len()).to_equal(2)
expect(params[0].name).to_equal("T")
expect(params[0].bounds.len()).to_equal(0)
expect(params[1].name).to_equal("U")
expect(params[1].bounds.len()).to_equal(3)
bound_transport_named(params[1].bounds[0], "First", 0)
bound_transport_named(params[1].bounds[1], "Second", 0)
bound_transport_named(params[1].bounds[2], "Third", 0)
expect(params[0].has_default).to_be(false)
expect(params[1].has_default).to_be(false)
```

</details>

#### preserves structured trait arguments without spelling flattening

- Use the canonical type parser on retained where bound source


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Use the canonical type parser on retained where bound source")
val parsed = bound_transport_parse("fn carry<T, U>(a: T, b: U) -> U where U: Carrier<T>:\n    b\n")
val bound = parsed.functions["carry"].type_params[1].bounds[0]
bound_transport_named(bound, "Carrier", 1)
match bound.kind:
    case TypeKind.Named(_, args): bound_transport_named(args[0], "T", 0)
    case _: fail("missing structured trait argument")
```

</details>

#### does not leak inline bounds between declarations sharing T

- Keep each parsed constraint row declaration local
   - Expected: parsed.functions["bounded"].type_params[0].bounds.len() equals `1`
   - Expected: parsed.functions["plain"].type_params[0].bounds.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Keep each parsed constraint row declaration local")
val parsed = bound_transport_parse("fn bounded<T: First>(x: T) -> T:\n    x\nfn plain<T>(x: T) -> T:\n    x\n")
expect(parsed.functions["bounded"].type_params[0].bounds.len()).to_equal(1)
expect(parsed.functions["plain"].type_params[0].bounds.len()).to_equal(0)
```

</details>

#### does not reinterpret hardware candidate and limit lists as traits

- Preserve existing hardware grammar and exclude those rows from trait conjunctions
   - Expected: params.len() equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve existing hardware grammar and exclude those rows from trait conjunctions")
val parsed = bound_transport_parse("fn hw<T candidates [i64, *], U limits [i64], V: [i64]>(x: T) -> T:\n    x\n")
val params = parsed.functions["hw"].type_params
expect(params.len()).to_equal(3)
for parameter in params: expect(parameter.bounds.len()).to_equal(0)
```

</details>

#### lowers actual source bounds to the declared same-module trait symbol

- Run the public frontend and actual HIR lowering without injected bounds
   - Expected: lowering.errors.len() equals `0`
   - Expected: function.type_params[0].bounds.len() equals `0`
   - Expected: function.type_params[1].bounds.len() equals `1`
   - Expected: args.len() equals `0`
   - Expected: id equals `trait_.symbol`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the public frontend and actual HIR lowering without injected bounds")
val parsed = bound_transport_parse("trait Marked:\n    fn mark(self) -> i64:\n        1\nfn choose<T, U: Marked>(a: T, b: U) -> U:\n    b\n")
var lowering = HirLowering.with_filename("bound_transport.spl")
val module = lowering.lower_module(parsed)
expect(lowering.errors.len()).to_equal(0)
val function = bound_transport_function(module, "choose")
expect(function.type_params[0].bounds.len()).to_equal(0)
expect(function.type_params[1].bounds.len()).to_equal(1)
var found_trait = false
match function.type_params[1].bounds[0].kind:
    case HirTypeKind.Named(id, args):
        expect(args.len()).to_equal(0)
        for trait_ in module.traits.values():
            if trait_.name == "Marked":
                expect(id).to_equal(trait_.symbol)
                found_trait = true
    case _: fail("bound lost its HIR trait identity")
expect(found_trait).to_be(true)
expect(function.type_params[0].symbol == function.type_params[1].symbol).to_be(false)
```

</details>

#### reports malformed and undeclared where subjects through the parser

- Reject malformed fragments instead of silently dropping them


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject malformed fragments instead of silently dropping them")
val malformed = parse_full_frontend("fn f<T>(x: T) -> T where T: Marked garbage:\n    x\n", "bad_bound.spl", "bad_bound", Logger(level: 0))
expect(parser_has_errors()).to_be(true)
expect(parser_get_errors().len()).to_be_greater_than(0)
val unknown = parse_full_frontend("fn f<T>(x: T) -> T where U: Marked:\n    x\n", "bad_subject.spl", "bad_subject", Logger(level: 0))
expect(parser_has_errors()).to_be(true)
expect(parser_get_errors().join("\n")).to_contain("not a declared type parameter")
```

</details>

#### reports an unknown trait at HIR lowering rather than accepting an unbounded function

- Retain unknown names so the real type resolver diagnoses them


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Retain unknown names so the real type resolver diagnoses them")
val parsed = bound_transport_parse("fn f<T: MissingTrait>(x: T) -> T:\n    x\n")
var lowering = HirLowering.with_filename("bound_transport.spl")
val module = lowering.lower_module(parsed)
expect(lowering.errors.len()).to_be_greater_than(0)
```

</details>

#### does not publish a cold flat capture rejected during bound conversion

- Exercise actual capture arm, parser, bridge validation and capture take
   - Expected: flat_pool_capture_take() equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Exercise actual capture arm, parser, bridge validation and capture take")
flat_pool_capture_arm()
val parsed = parse_and_build_module_scoped(
    "fn f<T>(x: T) -> T where T: Marked garbage:\n    x\n",
    "invalid_cold_bound.spl", false)
expect(parser_has_errors()).to_be(true)
expect(parser_get_errors().join("\n")).to_contain("invalid generic trait bound")
expect(flat_pool_capture_take()).to_equal("")
```

</details>

#### restores captured structured and inline bounds after unrelated pool reuse

- Preserve binder rows and Named argument nodes through the actual cache API
   - Expected: params.len() equals `2`
   - Expected: params[0].name equals `T`
   - Expected: params[0].bounds.len() equals `0`
   - Expected: params[1].name equals `U`
   - Expected: params[1].bounds.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve binder rows and Named argument nodes through the actual cache API")
val source = "fn f<T, U: First>(x: T, y: U) -> U where U: Carrier<T>:\n    y\n"
flat_pool_capture_arm()
val original = parse_and_build_module_scoped(source, "bound_cache.spl", false)
expect(parser_has_errors()).to_be(false)
val blob = flat_pool_capture_take()
expect(blob.len()).to_be_greater_than(0)
val replacement = parse_and_build_module_scoped("fn other() -> i64:\n    9\n", "other.spl", false)
val restored = build_module_from_flat_pool_blob(blob, source, "bound_cache.spl")
expect(restored.is_some()).to_be(true)
expect(parser_has_errors()).to_be(false)
val params = restored.unwrap().functions["f"].type_params
expect(params.len()).to_equal(2)
expect(params[0].name).to_equal("T")
expect(params[0].bounds.len()).to_equal(0)
expect(params[1].name).to_equal("U")
expect(params[1].bounds.len()).to_equal(2)
bound_transport_named(params[1].bounds[0], "First", 0)
bound_transport_named(params[1].bounds[1], "Carrier", 1)
match params[1].bounds[1].kind:
    case TypeKind.Named(_, args): bound_transport_named(args[0], "T", 0)
    case _: fail("cache lost the structured trait argument")
```

</details>

#### refuses a restored flat pool whose retained bound fragment is malformed

- Mutate the real flat declaration constraint API then serialize it normally


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Mutate the real flat declaration constraint API then serialize it normally")
val source = "fn f<T: Marked>(x: T) -> T:\n    x\n"
val original = parse_and_build_module_scoped(source, "bad_bound_cache.spl", false)
expect(parser_has_errors()).to_be(false)
var changed = false
for i in 0..module_decl_count_get():
    val declaration = module_decl_at(i)
    if decl_get_name(declaration) == "f":
        decl_set_type_param_constraints(declaration, [["Marked garbage"]])
        changed = true
expect(changed).to_be(true)
expect(parser_has_errors()).to_be(false)
val blob = flat_pools_dump_all()
expect(blob.len()).to_be_greater_than(0)
val restored = build_module_from_flat_pool_blob(blob, source, "bad_bound_cache.spl")
expect(restored.is_some()).to_be(false)
expect(parser_has_errors()).to_be(true)
expect(parser_get_errors().join("\n")).to_contain("invalid generic trait bound")
```

</details>

### const generic parameter transport

#### carries a const parameter as a binder with no trait bound

- Parse fn<T: First, const N: usize>; the const row marker is not a bound
   - Expected: params.len() equals `2`
   - Expected: params[0].name equals `T`
   - Expected: params[0].bounds.len() equals `1`
   - Expected: params[1].name equals `N`
   - Expected: params[1].bounds.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse fn<T: First, const N: usize>; the const row marker is not a bound")
val parsed = bound_transport_parse("fn fill<T: First, const N: usize>(x: T) -> T:\n    x\n")
val params = parsed.functions["fill"].type_params
expect(params.len()).to_equal(2)
expect(params[0].name).to_equal("T")
expect(params[0].bounds.len()).to_equal(1)
bound_transport_named(params[0].bounds[0], "First", 0)
expect(params[1].name).to_equal("N")
expect(params[1].bounds.len()).to_equal(0)
expect(params[1].has_default).to_be(false)
```

</details>

#### accepts the legacy bracket form with a const parameter

- Parse fn[T, const N: usize]; deprecated form, same binders
   - Expected: params.len() equals `2`
   - Expected: params[1].name equals `N`
   - Expected: params[1].bounds.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse fn[T, const N: usize]; deprecated form, same binders")
val parsed = bound_transport_parse("fn fill2[T, const N: usize](x: T) -> T:\n    x\n")
val params = parsed.functions["fill2"].type_params
expect(params.len()).to_equal(2)
expect(params[1].name).to_equal("N")
expect(params[1].bounds.len()).to_equal(0)
```

</details>

#### restores a const parameter through the flat pool cache without a bound

- Round-trip the const row marker through the actual cache API
   - Expected: params.len() equals `1`
   - Expected: params[0].name equals `N`
   - Expected: params[0].bounds.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Round-trip the const row marker through the actual cache API")
val source = "struct Buf<T, const N: usize>:\n    first: T\nfn g<const N: i64>() -> i64:\n    0\n"
flat_pool_capture_arm()
val original = parse_and_build_module_scoped(source, "const_cache.spl", false)
expect(parser_has_errors()).to_be(false)
val blob = flat_pool_capture_take()
expect(blob.len()).to_be_greater_than(0)
val restored = build_module_from_flat_pool_blob(blob, source, "const_cache.spl")
expect(restored.is_some()).to_be(true)
expect(parser_has_errors()).to_be(false)
val params = restored.unwrap().functions["g"].type_params
expect(params.len()).to_equal(1)
expect(params[0].name).to_equal("N")
expect(params[0].bounds.len()).to_equal(0)
```

</details>

### const generic parameters fail closed

#### records the const parameter type on ParserTypeParam

- const_type is the declared type text; an ordinary type parameter has None
   - Expected: params[1].const_type.unwrap() equals `usize`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("const_type is the declared type text; an ordinary type parameter has None")
val parsed = bound_transport_parse("fn fill<T: First, const N: usize>(x: T) -> T:\n    x\n")
val params = parsed.functions["fill"].type_params
expect(params[0].const_type.is_some()).to_be(false)
expect(params[1].const_type.is_some()).to_be(true)
expect(params[1].const_type.unwrap()).to_equal("usize")
```

</details>

#### keeps const_type through the flat pool cache

- The #const: row marker round-trips; the converter fills const_type from it
   - Expected: params[0].const_type.unwrap() equals `i64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("The #const: row marker round-trips; the converter fills const_type from it")
val source = "fn g<const N: i64>() -> i64:\n    0\n"
flat_pool_capture_arm()
val original = parse_and_build_module_scoped(source, "const_cache2.spl", false)
val blob = flat_pool_capture_take()
val restored = build_module_from_flat_pool_blob(blob, source, "const_cache2.spl")
expect(restored.is_some()).to_be(true)
val params = restored.unwrap().functions["g"].type_params
expect(params[0].const_type.unwrap()).to_equal("i64")
```

</details>

#### rejects a const parameter on a function at HIR lowering

- N must not lower as an ordinary type parameter


<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("N must not lower as an ordinary type parameter")
expect(const_param_lowering_errors("fn g<const N: i64>() -> i64:\n    0\n")).to_contain("const generic parameters are not supported")
```

</details>

#### rejects a const parameter on a struct at HIR lowering

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(const_param_lowering_errors("struct Buf<T, const N: usize>:\n    first: T\n")).to_contain("const generic parameters are not supported")
```

</details>

#### rejects a const parameter on an enum at HIR lowering

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(const_param_lowering_errors("enum Slot<const N: i64>:\n    Empty\n")).to_contain("const generic parameters are not supported")
```

</details>

#### rejects a const parameter on a type alias at HIR lowering

- type Arr<const N: i64> must not lower N as an ordinary alias formal
   - Expected: parsed.type_aliases["Arr"].type_params[0].const_type.unwrap() equals `i64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("type Arr<const N: i64> must not lower N as an ordinary alias formal")
val parsed = bound_transport_parse("type Arr<const N: i64> = [i64]\n")
expect(parsed.type_aliases["Arr"].type_params[0].const_type.unwrap()).to_equal("i64")
expect(const_param_lowering_errors("type Arr<const N: i64> = [i64]\n")).to_contain("const generic parameters are not supported")
```

</details>

#### does not reject an ordinary type parameter

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(const_param_lowering_errors("fn h<T>(x: T) -> T:\n    x\n")).to_equal("")
```

</details>

#### transports a const parameter on an impl header and rejects it at HIR lowering

- impl headers preserve const_type instead of dropping bound rows
   - Expected: parsed.impls[0].type_params.len() equals `1`
   - Expected: parsed.impls[0].type_params[0].const_type.unwrap() equals `i64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("impl headers preserve const_type instead of dropping bound rows")
val impl_src = "struct Buf:\n    n: i64\nimpl<const N: i64> Buf:\n    fn get() -> i64:\n        0\n"
val parsed = bound_transport_parse(impl_src)
expect(parsed.impls[0].type_params.len()).to_equal(1)
expect(parsed.impls[0].type_params[0].const_type.unwrap()).to_equal("i64")
expect(const_param_lowering_errors(impl_src)).to_contain("const generic parameters are not supported")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/frontend/generic_bound_transport_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering canonical generic bound transport, const generic parameter transport, const generic parameters fail closed.
- canonical generic bound transport
- const generic parameter transport
- const generic parameters fail closed

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 21 |
| Active scenarios | 21 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
