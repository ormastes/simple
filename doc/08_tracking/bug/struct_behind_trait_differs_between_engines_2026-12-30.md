# A struct behind a trait: three engines, three answers (2026-12-30)

**Status:** open. Seen with seed fb5428f3 (built 2026-12-30) and a self-hosted
Stage 2 (sha256 d431057fd662).

`put(1)` adds one to a field and returns it. The value goes into a list entry
(`store: Store`), an adapter field, a parameter and a local `val`. Each caller
calls `put(1)` twice and prints the second answer, in the order of the table.

```simple
trait Store:
    me put(value: i64) -> i64

struct Copied:
    held: i64

impl Store for Copied:
    me put(value: i64) -> i64:
        self.held = self.held + value
        self.held

struct Entry:
    store: Store

class Manager:
    entries: [Entry]

impl Manager:
    fn by_index() -> i64:
        self.entries[0].store.put(1)
        self.entries[0].store.put(1)
    fn by_val() -> i64:
        val entry = self.entries[0]
        entry.store.put(1)
        entry.store.put(1)
    me by_me() -> i64:
        val entry = self.entries[0]
        entry.store.put(1)
        entry.store.put(1)

class Adapter:
    inner: Store

impl Adapter:
    fn forward() -> i64:
        self.inner.put(1)
        self.inner.put(1)

fn by_parameter(store: Store) -> i64:
    store.put(1)
    store.put(1)
```

| engine | list element | `val` of the entry | the same in `me` | adapter | parameter | local `val` |
|---|---|---|---|---|---|---|
| interpreter | 2 | 4 | 4 | 2 | 2 | 2 |
| JIT | 2 | 4 | 6 | 8 | 10 | 12 |
| self-hosted native | 2 | 4 | 6 | 2 | 2 | 2 |

With `class Copied` all engines print 2, 4, 6, 8, 10, 12.

A struct is a value, so an adapter, a parameter and a new `val` have their own
copy: 2 is right there. The JIT shares one object among all of them. For the
third column interpreter and native differ as well: whether a `val` copy of a
list entry copies the struct behind the trait has to be decided once.

**Used today:** `DbFsDriver` is a struct and goes through the trait `Filesystem`
at the DBFS start of SimpleOS. It loses no file data, because its inodes and
handles are in module tables under `inst_id`; the only field that a method
changes is the counter `flush_count`.
