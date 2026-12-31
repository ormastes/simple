# A plain 3 assigned to an optional member of a module tuple becomes nil

Status: open 2026-12-31, P1: a wrong value without an error. Compiled natively with the
compiler sources run by the seed, on Linux x86_64 with release/1.0.0 0c83b72f63b. The seed
interpreter is right (it prints the first member as `Option::Some(1)` before the assignment).

```
fn opt() -> i64?:
    Some(1)

var x = (opt(), 1)

fn set():
    x = (3, 2)

fn main():
    set()
    print("{x.0} {x.1}")      # wanted 3 2, prints nil 2
```

`x.0.is_none()` is true as well.

Cause, read in the source, not proven by a repair: `lower_tuple_lit`
(`src/compiler/50.mir/_MirLoweringExpr/method_calls_collection_literals_v1.spl:2028`) has no
branch that makes an option of a plain number for a `T?` member. The plain word 3 is stored,
and that is the word of nil.

| module variable | assigned | member read back |
|---|---|---|
| `var x = (opt(), 1)` | `(3, 2)` | nil |
| the same | `(n, 2)` with `val n = 3` | nil |
| `var x = (1, (opt(), 1))` | `(1, (3, 2))` | nil |
| `var x: (i64?, i64) = (opt(), 1)` | `(3, 2)` | nil |
| `var x: (i64, (i64?, i64)) = (1, (opt(), 1))` | `(1, (3, 2))` | nil |
| `var x = [(opt(), 1)]` | `[(3, 2)]` | nil |
| `var x = (opt(), 1)` | `(Some(3), 2)` | 3, right |
| `var x = (1, (opt(), 1))` | `(1, (Some(3), 2))` | 3, right |
| first member `text?`, assigned `"3"` | `("3", 2)` | 3, right |
| first member `f64?`, assigned `3.5` | `(3.5, 2)` | 3.5, right |

The same tuple in a local variable is right, with and without a written type.

Workaround: write `Some(3)`. For a variable, `Some(n)` should do the same but was not run.
Writing the type of the module variable does not help.

The first and the third row gave nil before #22723 too: run 52929408224 on 43c52af37f5
(first row), run 52925964836 on 74cc8a75e2d (third row; that run was cancelled later, this
job had finished). The other rows ran only on 0c83b72f63b.

Related:

- `native_scalar_in_optional_tuple_member_three_is_nil_2026-12-30` is the general form. It is
  in the open draft #22541, not on release.
- #22609 changes how such members are stored. It is on hold and was not run for these
  programs. Its own record, `native_optional_tuple_member_remaining_places_2026-12-31`, lists
  a module `val` with a written type as still wrong.
