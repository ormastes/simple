# Native code generation needs gigabytes for a large byte literal

**Bug ID:** `native_codegen_memory_large_u8_literal_2026-12-22`
**Status:** open (P2); the shader tables have a workaround on branch work/rel100-spirv-split480-20261222, not landed
**Created:** 2026-12-22
**Updated:** 2026-12-22
**Reproducible by:** a program with one function that returns a `[u8]` literal of 5760 bytes, native-build, rc.71, 4 threads
**Shard:** `doc/08_tracking/bug/db/native_codegen_memory_large_u8_literal_2026-12-22.sdn`

## Description

Peak private memory of a native build grows faster than linearly with the largest literal in one function.
One run each, Windows, own fresh cache, limit 8 GB:

| Program | Bytes | Peak MB |
|---|---|---|
| empty | 0 | 697 |
| 1 function of 2880 | 2880 | 3076 |
| 2 functions of 2880, one module | 5760 | 3831 |
| 2 modules of 2880 each | 5760 | 2931 |
| 1 function of 5760 | 5760 | 6360 |
| glass table, parts of 2880 | 20688 | over 9422, stopped |
| glass table, parts of 960 | 20688 | 5620 |
| glass table, parts of 480 | 20688 | 4221 |
| glass table, parts of 240 | 20688 | 3901 |
| glass table as hex text | 20688 | 1746 |
| font table, parts of 480 | 18568 | 4359 |
| glass and font, parts of 480 | 39256 | 5059 |

In the stopped build the front end was finished after 35 s; the growth came after it, in code generation.
The cause in the compiler has not been looked for. A build of the render program with ten table modules
in one batch was stopped at 34.7 GB; that the tables explain all of it is not shown.

## Workaround

Every SPIR-V table is split into functions of at most 480 bytes (`scripts/tool/spirv-words-to-parts.shs`).
`scripts/check/check-spirv-table-bytes.shs` refuses a larger literal in these files and any changed byte.

## Open

Even in parts of 480 bytes, 18 to 20 KB of table cost more than 3 GB. The compiler should place a constant
byte literal in read-only data instead of generating code for every element.
