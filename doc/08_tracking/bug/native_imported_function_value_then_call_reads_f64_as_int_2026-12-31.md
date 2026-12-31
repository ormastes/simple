# Native: naming an imported function as a value makes a later direct call to it return a wrong number

Status: verification pending (2026-12-31): repaired by 1e43d3793a1 and native programs run; the
check with a rebuilt Stage 2 compiler is open. P1: a wrong value without an error. Seen
natively on Windows x86_64 and Linux x86_64, compiled with LLVM by the release sources run by
the seed. The interpreter is right.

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
and the word was then converted to an f64. The fault does not show on
the Cranelift JIT path: the same program, value first, is right there without the repair. A
Cranelift native build was not run.

Repair: the value carries the declared type of the function (`function_value_type_v1`).
It covers a function of the same module named as a value too, not only an imported one; that
form was right before and stays right.

## Native programs, release fdbc96e7088 against the repair

Built with LLVM. Every program names the function as a value before it calls it directly,
unless its name says otherwise. Linux x86_64:

| set | wrong before, right now | right before and now | wrong or refused before and now | right before, wrong now |
|---|---|---|---|---|
| 9 programs: default or not, value or call first | 3 | 6 | 0 | 0 |
| 34 programs: result types, places the value is kept, two importers | 11 | 19 | 4 | 0 |
| 20 programs: alias, re-export, defaults, closure, module variable, module order | 11 | 4 | 5 | 0 |
| the spec, 3 cases | 2 | 1 | 0 | 0 |

The repair ran at fc4b1b1cdf4, the branch head merged by 1e43d3793a1. The 34 and the 20 programs
give the same counts on Windows x86_64.

Four of the 20 have two functions `k` with different result types (f64 beside text or i64):
two modules imported with an alias, two importers, and an own `k` beside an imported one. All
four printed a wrong f64 before and are right now.

Four further programs ran on the Cranelift JIT path, on Linux and Windows, with the same outcome
before and after: three right (f64 called only, f64 value first, a bounded generic that returns its
parameter), one refused (a bounded generic that returns f64, `E-JIT-STATICS`).

The programs that stay wrong or refused have their own records:
`native_function_value_forms_refused_2026-12-31` and
`native_bounded_generic_function_value_crash_2026-12-31`.

Workaround: call the function once before naming it as a value, or call it through the value.

Spec: `test/01_unit/compiler/50.mir/imported_function_value_spec.spl`.
