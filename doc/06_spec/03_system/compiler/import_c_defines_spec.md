# Import C Defines Specification

> <details>

<!-- sdn-diagram:id=import_c_defines_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=import_c_defines_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

import_c_defines_spec -> std
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=import_c_defines_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 19 | 19 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Import C Defines Specification

## Scenarios

### import_c defines — system config forwarding

#### preprocessor accepts initial_defines parameter

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("COUNT", {"COUNT": "12"}).0).to_equal("12")
```

</details>

#### initial defines are copied into active define table

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val initial = {"A": "9"}
val result = c_preprocess("A\n#undef A\nA", initial)
expect(result.0).to_equal("9\nA")
expect(initial["A"]).to_equal("9")
```

</details>

#### CImportDefine carries name and value for forwarding

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = read_text("src/compiler/10.frontend/c_import/__init__.spl")
expect(src.contains("struct CImportDefine:")).to_equal(true)
expect(src.contains("name: text")).to_equal(true)
expect(src.contains("value: text")).to_equal(true)
```

</details>

#### build_define_map converts CImportDefine list to map

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val src = read_text("src/compiler/10.frontend/c_import/__init__.spl")
expect(src.contains("fn build_define_map(forwards: [CImportDefine]) -> {text: text}")).to_equal(true)
expect(src.contains("result[fwd.name] = fwd.value")).to_equal(true)
```

</details>

### import_c defines — preprocessor conditionals

#### handles #ifdef with define table lookup

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess("#ifdef MODE\non\n#else\noff\n#endif", {"MODE": "0"})
expect(result.0).to_equal("on")
```

</details>

#### handles #ifndef as inverse of #ifdef

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("#ifndef OMIT\nok\n#endif", {}).0).to_equal("ok")
```

</details>

#### keeps nested skipped branches inactive

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess("#if 0\n#if 1\nbad\n#endif\nbad\n#else\nok\n#endif", {})
expect(result.0).to_equal("ok")
expect(result.2.len()).to_equal(0)
```

</details>

#### evaluates defined() in #if conditions

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("#if defined(FLAG)\nok\n#endif", {"FLAG": "1"}).0).to_equal("ok")
```

</details>

### import_c defines — #define collection

#### collects defines during preprocessing

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("#define A 1\n#define B 2", {}).1.len()).to_equal(2)
```

</details>

#### detects integer values in defines

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val items = c_preprocess("#define LIMIT 0x2aU", {}).1
expect(items[0].is_integer).to_equal(true)
expect(items[0].int_value).to_equal(42)
```

</details>

#### extracts macro names and values

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val items = c_preprocess("#define COLOR blue", {}).1
expect(items[0].name).to_equal("COLOR")
expect(items[0].value).to_equal("blue")
```

</details>

#### flags unsupported function-like macros without substituting their bodies

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess("#define FN(x) (x)\nFN(5)", {})
expect(result.1.len()).to_equal(0)
expect(result.0).to_equal("FN(5)")
expect(result.2[0]).to_contain("unsupported function-like macro")
```

</details>

### import_c defines — macro expansion

#### expands defines as whole-word identifiers

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("#define N 1\nN + N", {}).0).to_equal("1 + 1")
```

</details>

#### checks word boundaries before and after match

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("preN N Npost", {"N": "1"}).0).to_equal("preN 1 Npost")
```

</details>

#### recognizes digits and underscores inside identifiers

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(c_preprocess("N_ N2 _N", {"N": "1"}).0).to_equal("N_ N2 _N")
```

</details>

### import_c defines — include processing

For filesystem includes, import `c_preprocess_with_include_root` from
`std.nogc_sync_mut.c_parser`. This replaces the former import from
`common.c_parser.c_preprocessor`. The host reader accepts quoted paths
under the supplied root, limits each header to 1 MiB and checks text encoding.

For an in-memory source set, import `c_preprocess_with_reader` from
`common.c_parser.c_preprocessor` and supply a function accepting the root
and relative path and returning `Result<text, text>`. The default
`c_preprocess` continues to reject active includes without a reader.

#### handles #include with file resolution

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess_with_include_root("#include \"packet.h\"", {"SERIAL": "1"}, "test/fixtures/c_parser")
expect(result.2.len()).to_equal(0)
expect(result.0).to_contain("uint8_t data[4]")
```

</details>

#### recursively preprocesses included files

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess_with_include_root("#include \"outer.h\"", {}, "test/fixtures/c_parser")
expect(result.2.len()).to_equal(0)
expect(result.0).to_contain("typedef struct Packet")
```

</details>

#### reports error for missing includes

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess_with_include_root("#include \"absent.h\"", {}, "test/fixtures/c_parser")
expect(result.2.len()).to_equal(1)
```

</details>

#### handles line continuation with backslash

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val result = c_preprocess("#define MSG hel\\\nlo\nMSG", {})
expect(result.0).to_equal("hello")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/03_system/compiler/import_c_defines_spec.spl` |
| Updated | 2026-06-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering:
- import_c defines — system config forwarding
- import_c defines — preprocessor conditionals
- import_c defines — #define collection
- import_c defines — macro expansion
- import_c defines — include processing

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 19 |
| Active scenarios | 19 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
