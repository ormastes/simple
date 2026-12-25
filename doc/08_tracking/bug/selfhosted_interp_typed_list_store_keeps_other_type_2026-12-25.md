# A typed number list takes values of another type (interpreters)

**Status:** Verification pending (P2), 2026-12-25. Self-hosted interpreter repaired; the Rust seed interpreter is not.
**Date:** 2026-12-25

```
var f: [f64] = [1.5, 2.5]
f.fill(0)      # self-hosted: [0, 0], integers in a list of f64
f.fill("x")    # self-hosted and seed interpreter: accepted
```

**Rule:** an element with a static integer type is widened to f64. An integer hidden in `any`, an integer from another
list, a text, a bool and nil stop with a runtime type error, and nothing is written. `v as f64` converts.

## Self-hosted interpreter

The same defect was in every store: `fill`, `push`, `append`, `insert`, `xs[i] = v`, `set`, `fill_span`, `write_span`,
`extend`, in `concat`, `+` and `+=`, and in a list built by a literal, a comprehension or `map` for a declared local.
Lists of `i64` and `bool` had it too.

**Cause:** `narrow_for_receiver` only narrowed small integers and f32.

**Fix:** every store goes through `value_for_element` (`interpreter_places.spl`), before the list is written. Whether
an integer is hidden in `any` is read from the expression: a variable, field, element, call, method result or
arithmetic whose type is `any`. Of a joined list only the elements of a literal written in place can widen.

**Report:** a refused store into `[f64]` prints the line of the native `rt_typed_f64_store_type_trap` and ends the program
with status 70, `[f32]` the same with its own name. Lists of `i64` and `bool` stop with the interpreter's type error.

**Spec:** `test/01_unit/compiler/backend/interpreter_typed_list_store_spec.spl`

An `any` behind a local without a type (`val k = f()`), a `match` binding or a loop variable is found through its
initializer, subject or list (`source_is_any`): one search of the module's code, on first need.
Measured on `interpreter_places.spl` (about 1,700 lines, 73 functions, interpreted by the seed on a loaded host): 1.7 s for
the search, 155 s for parsing and lowering the same file. A program with six integer pushes searched its module once.

## Open

- A list without a declared type (`var a = [1.5]`) and a list of `text` still take every value.
- A list passed as an argument, returned, or stored in a variable or field is not checked as a whole. Measured
  2026-12-25 with an argument, a declared variable and a field of type `[f64]`; all three behave alike:

  | source | arrives as |
  |---|---|
  | `[any]` with `[1, 2]` / with `["q"]` | `[1, 2]` / `[q]` |
  | `[i64]` with `[1, 2]` | `[1, 2]`, and `xs[0] / 2` in the callee is 0 |
  | `[text]` with `["q"]` | `[q]` |
  | `[bool]` with `[true]` | `[true]` |
  | `var a = [1, 2]`, no written type | `[1, 2]` (argument only) |

  Decided 2026-12-25: no walk at run time. The source type is known at compile time, so this becomes a compiler
  warning and later an error, in all lanes at once. The last row, whose type is open, needs the inferred type there.
- The Rust seed interpreter accepts `fill("x")` into a list of f64. It converts the literal in `f.extend([1, 2])` but not
  in `f = f + [1]`: `[0.5, 1]`, also in a seed built after 4f50b17854d. This interpreter and compiled code widen both.
