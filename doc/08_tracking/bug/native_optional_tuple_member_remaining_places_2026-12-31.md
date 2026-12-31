# A plain 3 in an optional member of a tuple: places that still store the word of nil

Status: open 2026-12-31, P1: a wrong value without an error. Seen natively on Windows x86_64
with the compiler sources run by the seed. The seed interpreter is right.

A tuple literal for a declared tuple makes the option of a scalar member `T?` in a
variable, argument, result, field, list literal, `if` and `match`
(`tuple_optional_members_spec.spl`). These places still store the plain word, and the word
of 3 is the word of nil:

| place | program | wanted | read back |
|---|---|---|---|
| `push` | `var ys: [(i64?, text?)] = []`, `ys.push((3, "p"))` | 3 | nil |
| value in a dictionary literal | `val d: Dict<text, (i64?, text?)> = {"k": (3, "d")}`, `d["k"]` passed to a function | 3 | nil |
| assigned dictionary value | `d["k"] = (3, "d")` | 3 | nil |
| assigned list element | `xs[0] = (3, "d")` | 3 | nil |
| payload of an option | a function `-> (i64?, text?)?` gives `Some((3, "o"))` | 3 | nil |
| payload of a result | a function `-> Result<(i64?, text?), text>` gives `Ok((3, "k"))` | 3 | nil |
| result of a function that ends in a `match` on a text or a bool | `match s:` with `case "a": (3, "m")` as the last expression of a function `-> (i64?, text?)` | 3 | nil |
| result of a lambda | `val f: fn(i64) -> (i64?, text?) = \n: (n, "a")`, `f(3)` | 3 | nil |
| `val` of a module | `val M: (i64?, text?) = (3, "v")` at module level | 3 | nil |

A function that ends in a `match` on a text or a bool still gives nil for a plain 3 in such a member; this change does not repair it.

Workaround, checked for `push`, the option and the result: write `Some(3)`, or put the tuple
in a declared variable first. For the dictionary literal `Some(3)` is checked.

Two conversions of a variable `n: i64? = 3` in a tuple literal are wrong as well, with and without
the option: into a member `u64?` it reads 0, into `i64??` it reads as an inner nil. A
variable that is nil reads as an outer nil in `i64??`.

## Cost of the option

A plain value for such a member allocates an option now. A native loop that calls a function
`-> (i64?, Err?)`, Windows x86_64, `-O1`, median of three runs on a shared machine:

| value returned, 10 million calls | before | after | peak memory before | after |
|---|---|---|---|---|
| a plain `i64` | 1983 ms, sum wrong by 3 | 4604 ms | 568 MB | 1157 MB |
| a written `Some(v)` | 5039 ms | 4685 ms | 1157 MB | 1157 MB |
| a variable `i64?` | 4347 ms | 4511 ms | 1157 MB | 1157 MB |

`execir.spl` returns `Some(v)` (second row) and `mir_interpreter.spl` its `i64?` field (third row).

Accepted 2026-12-31: the fast form gave wrong sums (3 was read as nil), and the right one
costs what `Some(v)` already cost. Open costs:

- One allocation for each optional scalar member of a returned tuple that has a plain value.
- Measured: the memory grows with the number of calls, before and after the change. Read in
  the LLVM text of this loop: the caller has no call that frees the tuple or its option,
  so nothing frees them at the end of its scope.
