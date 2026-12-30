# Calling a function value of a module by its name does not build natively

**Status:** open (P1)

```simple
val INC: fn(i64) -> i64 = \n: n + 1
fn main() -> i64:
    print "{INC(4)}"
    0
```

The native build ends in a clang error: the LLVM text of the module holds the word `simple_llvm_codegen_error`
(`main0.ll:4:1: error: expected top-level entity`). Without the written type the result is the same. Expected: `5`.

Passing the value to a typed parameter builds and is right (`ap(INC)` gives 5).

Seen on the parent d45529fbef4 of the lambda typing commit d18b8c7ee50 and on the commit itself, so it is older than the
lambda typing. The text comes from `llvm_ir_builder.spl:818`; which call path asks for it is not examined.
