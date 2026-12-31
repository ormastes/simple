# Native: naming an imported function as a value makes a later direct call to it return a wrong number

Status: repair written, native run of the repair pending (2026-12-31). P1: a wrong value
without an error. Seen natively on Windows x86_64 with release d5b061d1c2e run by the seed.
The interpreter is right.

    # own.spl
    pub fn k(n: f64) -> f64:
        n

    # app.spl
    use own.{k}

    fn main():
        val f = k
        print("{k(1.5)} {f(3.5)}")

Wanted `1.5 3.5`, printed `2140767226865.0 3.5`; the first number changes from run to run.

| program | release |
|---|---|
| `val f = k` before `k(1.5)`, with or without a default for `n` | wrong |
| `k(1.5)` before `val f = k` | right |
| both functions in one module | right |
| result `text` or `i64`, value first | right |

Cause, read in the LLVM text: a function named as a value was given the signature "result i64"
(`expr_dispatch.spl`, `named_function_operand`). The LLVM backend remembers the result type of
an imported function from its first use, so `k` was declared and called as `i64 @own.k(...)`,
and the word was then converted to an f64. Cranelift declares an import from the same
signature; it was not run.

Repair: the value carries the declared type of the function (`function_value_type_v1`).

Workaround: call the function once before naming it as a value, or call it through the value.

Spec: `test/01_unit/compiler/50.mir/imported_function_value_spec.spl`.
