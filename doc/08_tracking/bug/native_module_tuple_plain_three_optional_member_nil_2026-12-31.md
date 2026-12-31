# A plain 3 assigned to an optional member of a module tuple becomes nil

Status: open 2026-12-31, P1: a wrong value without an error. Compiled natively with the
compiler sources run by the seed, on Linux x86_64 with release/1.0.0 0c83b72f63b. The seed
interpreter is right.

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

`x.0.is_none()` is true as well. A plain 3 is stored as its tagged word, and that word is
also the word of nil.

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

The first and the third row gave nil on release before #22723 too, so that change did not
cause them. The other rows ran only after it.

Open repair: #22609 stores an option for such a member. It is on hold because of five regressions.
Its branch has the record `native_optional_tuple_member_remaining_places_2026-12-31`, which
lists more places, among them `push`, dictionary values and list elements.
