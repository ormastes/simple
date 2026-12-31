# The Rust seed counts `pri` on a struct field as an extra field

- **Date:** 2026-12-31
- **Status:** open
- **Severity:** High for compiler builds. Wrong values or a crash, no error at build time.
- **Area:** Rust seed (`src/compiler_rust`), struct fields; the parser place was not located

## Reproduction

```simple
struct Hidden:
    pri taken: i64
    pri stat: i64
fn main() -> i64:
    val h = Hidden(7, 9)
    val n = Hidden(taken: 7, stat: 9)
    print "hidden={h.taken},{h.stat} named={n.taken},{n.stat}"
    0
```

| Compiler | Output |
| --- | --- |
| seed `native-build` | `hidden=9,3 named=7,9` |
| pure-Simple compiler, `run` | `hidden=7,9 named=7,9` |

`3` is the nil word. The struct gets the slots `pri, taken, pri, stat`. A
constructor with positional arguments fills slots 0 and 1; reads use 1 and 3.
Named arguments are right.

## Effect

A compiler built by the seed crashed at start (SIGSEGV in
`scv_blob_witness_remember_v1`) while the same source built by the pure-Simple
compiler was right. `NativeBuildSelectedCompilerV1(path, measured)` had the same
fault in every seed-built compiler, without a crash.

## State

Both places now avoid it: no `pri` in `compile_blob_witness_v1.spl`, named
arguments in `native_build_selected_compiler_v1.spl`. The two fields of the
latter are the only other `pri` fields in `src/compiler`, `src/app` and
`src/lib` (searched for four-space indents). The seed itself is not fixed.
