# Self-hosted LLVM native build of integer `**` fails: `@__simple_pow` is never declared

**Status:** OPEN (P2)
**Date:** 2026-12-22

## Symptom

`native-build --entry-closure --backend llvm` with a self-hosted Stage 2 compiler rejects any program that uses integer `**`:

```simple
fn ip(b: i64, e: i64) -> i64:
    b ** e
fn main():
    print "i64={ip(-7, 2)} {ip(3, 2)}"
```

```
module.ll:117:18: error: use of undefined value '@__simple_pow'
```

The build exits 1. The `u8` form fails the same way. The Rust seed prints `49 9` for this program on the interpreter, JIT and Cranelift native lanes.

## Measured on

Stage 2 sha256 `96b20877db57c5a96084907d8a8d8fc883313f2768f7d812bd3c139cbb646d34`, built from `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`, linux x86_64, LLVM 23.

## Likely cause (from reading the source, not proven by a fix)

`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl`, case `Pow`: the float arm registers its callee in `unknown_func_decls`, but the integer arm emits `call @__simple_pow` without doing so. The declaration exists only in the preamble built by `llvm_backend.spl`, which this module did not get. The integer arm also calls with the native word width and does not narrow the result, so check `u8`, `u16` and `i32` wrapping when fixing it.

## Not the same as

`BUG-INT-POW-NARROW-WIDTH-NO-WRAP-20261209` concerns the Rust seed's backends. `llvm_power_declaration_workaround_2026-10-14.md` describes the same missing declaration in an older producer; it has no database row.
