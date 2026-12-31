# The structs in the copied lists of a struct parameter are never freed

- **Id:** struct_param_copy_list_entries_never_freed_2026-12-31
- **Severity:** P2: memory grows with every call
- **Status:** open
- **Found:** 2026-12-31, while testing `struct_param_deep_copied_per_call_when_entry_stored_2026-12-31`

Where a by-value struct parameter is copied on entry, each struct in its lists is copied too. After the return those
structs stay allocated.

## Measured, 3986cfd56af1, linux_aarch64, native, default mode

| Program | Largest memory |
|---|---|
| below: 8,000 calls of two functions that write their own parameter, 200 entries | 392 MB |
| the same, built with a trial change that frees them | 1.5 MB |
| 5,000 calls of a reader that calls a method, 1,000 entries | 429 MB, also with the trial change |

The trial change freed them only in a function whose callees are proven to write nothing outside, because a callee
could keep one of them. It was not merged.

```simple
struct Q:
    num: i64
    name: text
struct P:
    ints: [i64]
    qs: [Q]
    more: [Q]
    n: i64

fn one(p: P, k: i64) -> i64:
    p.ints[0] = k
    p.ints[0] + p.qs[2].num
fn two(p: P, k: i64) -> i64:
    p.qs[1].num = k
    if k == 5: return p.more[0].num
    p.qs[1].num + p.more.len() + p.n

fn main() -> i64:
    var p = P(ints: [1, 2], qs: [], more: [Q(num: 7, name: "m")], n: 1)
    for i in 0..200: p.qs.push(Q(num: i, name: "n"))
    var t = 0
    for i in 0..8000: t = t + one(p, i) + two(p, i)
    print "{t} {p.ints[0]} {p.qs[1].num}"
    0
```
