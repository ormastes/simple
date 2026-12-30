# A list read from a class field: interpreter and JIT gave different answers (2026-12-30)

**Status:** shapes 1 to 3 are right in the seed fb5428f3 (built 2026-12-30);
shape 4 is open. All four differed in the older seed 8fa24ec3. Ahead-of-time
compiled code was not measured.

The rule (`doc/05_design/language/misc/memory.md`): an array is a value. A
returned or stored array is independent; a parameter is a read-only borrow, or
with `mut` an exclusive one.

All programs start with:

```simple
class Box:
    items: [i64]
```

| # | program | interpreter | JIT 8fa24ec3 | JIT fb5428f3 | by the rule |
|---|---|---|---|---|---|
| 1 | field returned by a method, caller pushes, prints the field's length | 1 | 2 | 1 | 1 |
| 2 | the same, returned inside `Ok` | 1 | 2 | 1 | 1 |
| 3 | field passed as an argument, the field grows in the call, prints the argument's length | 1 | 2 | 1 | 1 |
| 4 | field passed to a `mut` parameter that grows, prints the field's length in the call, then after it | 1, 2 | 2, 2 | 2, 2 | see below |

```simple
# 1                                  # 2
impl Box:                            impl Box:
    fn all() -> [i64]:                   fn all() -> Result<[i64], text>:
        self.items                           Ok(self.items)

fn main():                           fn main():
    var box = Box(items: [1])            var box = Box(items: [1])
    var got = box.all()                  var got = box.all().unwrap()
    got.push(2)                          got.push(2)
    print("{box.items.len()}")           print("{box.items.len()}")
```

```simple
# 3
fn read_after(mut box: Box, list: [i64]) -> i64:
    box.items.push(2)
    list.len()

fn main():
    var box = Box(items: [1])
    print("{read_after(box, box.items)}")
```

```simple
# 4
fn grow(mut box: Box, mut list: [i64]) -> i64:
    list.push(2)
    box.items.len()

fn main():
    var box = Box(items: [1])
    val inside = grow(box, box.items)
    print("{inside} {box.items.len()}")
```

In shape 4 both engines agree after the call. In the call the interpreter shows
the old field, because it writes a `mut` argument back when the call returns.
The call has two writers of one array, which an exclusive borrow does not allow,
so a compile error would be the clean answer. Whether it should be one is a
language decision that is still open.

Related, for Dict: `dict_var_copy_interp_copies_native_aliases_2026-12-24`.
