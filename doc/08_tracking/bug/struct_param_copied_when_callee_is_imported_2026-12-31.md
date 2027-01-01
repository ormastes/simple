# A struct argument is copied whole on every call when the function calls into another file

- **Id:** struct_param_copied_when_callee_is_imported_2026-12-31
- **Severity:** P1: the time of a call grows with the data of the argument instead of staying constant
- **Status:** open
- **Related closed single-file record:** `struct_param_still_copied_in_common_readers_2026-12-31` (`closed` via `#22760` / `9dacb41cfa9`)

A by-value struct parameter needs no copy when nothing writes to what the caller can reach while the function runs. The
compiler proves that inside one module only. If the function calls anything from another file, the proof gives up and
every call copies all lists and dictionaries of the argument. Values are right; time and memory are not.

## Measured: the same program as one file and as two

Release 7a5f7e5a99e (pre-`#22760`, before exit-free of cloned container struct entries), native, Windows, 2026-12-31. The release compiler source was run by a seed; this is not a self-hosted
build. Busy PC: median of six rounds that ran the two programs in alternating order. 100 calls, time in milliseconds, by
the number of entries in the struct. Both programs print the same totals. (Re-measuring on a post-`#22760` self-hosted
release build remains open; note `weight(a)` and `negated(a)` below are separate variants of `reader`, whereas
`## Reproduce` shows the short `bump(i)` variant.)

| What the reader does | one file: 500 / 1000 / 2000 | two files: 500 / 1000 / 2000 |
|---|---|---|
| calls nothing | 0.04 / 0.07 / 0.07 | 0.04 / 0.06 / 0.06 |
| **calls `bump(i)` on a number** | 0.07 / 0.06 / 0.07 | **14 / 49 / 90** |
| **calls `weight(a)` on a local struct** | 0.08 / 0.08 / 0.09 | **16 / 42 / 125** |
| **`val r = negated(a)`, then pushes a new struct built from `r`** | 0.12 / 0.17 / 0.18 | **17 / 59 / 70** |
| the short program below | 0.04 / 0.03 / 0.04 | **13 / 31 / 64** |

Only the call into another file is this bug. In one file, `stack.push(negated(a))` was repaired by `#22760`
(`rsf_fn_returns_isolated_struct_v1`), closing `struct_param_still_copied_in_common_readers_2026-12-31` (`9dacb41cfa9`).
Two single-file forms remain refused on `release/1.0.0` (verified by source inspection, separate from the import
refusal): `stack.push(if ...)` (`struct_param_read_only_v1.spl:750,844`) and explicit `Ok(...)`/`Err(...)`/`Some(...)`
wrapper calls (`struct_param_read_only_v1.spl:1634,1671-1673,2002-2003`; note `?` itself is accepted at `2063-2065`
and works on `Option` or `Unit`-returning functions without `Ok(...)`).

**The evaluator of `ormastes/simple-engineering` contains both the cross-file import and those remaining forms.
Repairing the import alone will not make it fast.**

## Measured: a real program

`partdown check` of `ormastes/simple-engineering` on one GitHub runner (run 52927761305, 15 rounds, median). The compiler
3bc027ac5fe does **not** have #22621, so this shows the size of the loss, not the state of release.

| Steps | rc.87 | 3bc027ac5fe | Times slower | Largest memory, MB |
|---|---|---|---|---|
| 250 | 33.7 ms | 110.8 ms | 3.3 | 9 and 26 |
| 500 | 66.9 ms | 266.9 ms | 4.0 | 14 and 54 |
| 1000 | 133.7 ms | 769.8 ms | 5.8 | 23 and 169 |
| 2000 | 275.7 ms | 2411.2 ms | 8.7 | 42 and 451 |

With `mut scope` on the evaluator, the same job: 75.9 / 158.3 / 319.4 / 646.1 ms with 3bc027ac5fe, 33.5 / 65.9 / 131.8 /
271.3 ms with rc.87. The growth is gone; a constant factor of 2.3 to 2.4 stays. It has another cause and is not part of this bug.

## Way around

- `mut` on the parameter: no copy. A write then changes the caller's value, so only for a function that writes nothing.
- Pass the parts that are read instead of the whole struct.

## Cause, read in the source

`rsf_harmless_callees_for_fn_v1` (`src/compiler/50.mir/_MirLowering/struct_param_read_only_v1.spl:1574-1837`) audits
every function and method that the body calls. For an imported one `rsf_module_function_v1` (`1383-1396,1671-1673`) and
`rsf_module_method_v1` (`1398-1410,1751-1753`) find no body in `self.lower_emit_fn_values` and refuse (`state = 0`).
That refusal is right as long as nothing else is known: the imported body can change without this module being compiled again.

What changed in that proof on 2026-12-31 does not touch imported callees:

- the proof moved to its own file (29d0baeb595);
- a program with advice always keeps the copy (cd88e90b0db);
- a pop from the function's own list is accepted (8de88261a3c);
- `#22760` (9aa0787a1a0 / 65589d9792d) renamed the helper to `rsf_harmless_callees_for_fn_v1`, added `rsf_fn_returns_isolated_struct_v1` for single-file pushed call results, and freed cloned container struct entries on exit (removing the O(N) leak while keeping the O(N) per-call copy for imported callees).

## Open, not explained: building that program takes 2.4 times as long

Same GitHub run, one build each: 557 s and 5,036 MB with rc.87, 1,323 s and 8,270 MB with 3bc027ac5fe (largest process).
The steps are read from the progress lines of the two build logs:

| Step | rc.87 | 3bc027ac5fe |
|---|---|---|
| code generation | 139 s | 482 s |
| MIR lowering | 178 s | 456 s |
| HIR | 144 s | 193 s |

#22744 found that the compiler itself copied whole modules this way and saved 8 to 15 % of the memory in three programs. Whether
the same cause explains these steps has not been measured. See also `native_build_rc91_doubles_memory_and_time_2026-12-31`.

## Reproduce

This program gave the last row of the first table.

`qty.spl`:

```simple
pub struct Quantity:
    num: i64
    den: i64

pub fn bump(k: i64) -> i64: k + 1
```

`main.spl`; for the comparison, put the content of `qty.spl` here in place of the `use` line:

```simple
use qty.{Quantity, bump}
extern fn rt_time_now_unix_micros() -> i64

struct Scope:
    at: Dict<text, i64>
    values: [Quantity]

fn reader(names: Scope, i: i64) -> i64:
    var stack: [Quantity] = []
    stack.push(names.values[i])
    stack[0].num + bump(i)

fn main():
    for n in [500, 1000, 2000]:
        var names = Scope(at: {}, values: [])
        for i in 0..n:
            names.at["v{i}"] = i
            names.values.push(Quantity(num: i + 7, den: 1))
        var total = 0
        val start = rt_time_now_unix_micros()
        for i in 0..100: total = total + reader(names, i)
        print "{n} entries: {rt_time_now_unix_micros() - start} us, total {total}"
```
