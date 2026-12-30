# A returned field of a local that dies there is copied

- Found: 2026-12-30, SimpleOS desktop heap (three copies of about 7 MB in the first two frames)
- Status: open, worked around in `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`
  (the function returns the result itself and leaves the engine in a class)
- Since: PR #22325 (8ae9b8bb23e6d)

```simple
struct Pic:
    px: [i64]
struct Owned:
    result: Pic
    n: i64

fn make() -> Owned:
    Owned(result: Pic(px: [1, 2, 3]), n: 1)

fn copied() -> Pic:
    val owned = make()
    owned.result        # copies px, and the first px is garbage

fn also_copied() -> Pic:
    make().result       # the same, without a name
```

Nothing else can reach `owned` after the return, so its field could be moved out.
A copy is right only while the owner lives on: a parameter, `self`, a global, a
list element, or a local that shares its value with one of them.

| Compiler | Place | Rule today |
|---|---|---|
| Rust seed | `expr_is_still_held_at_return` in `mir/lower/lowering_core.rs` | every field access is "still held", also of a call result (checked in the MIR) |
| Self-hosted | `m6_return_expr_needs_array_copy_v1` in `50.mir/_MirLoweringStmts/value_copy_resources_v1.spl` | every `Field` needs a copy, also of a call result (read in the source, not run) |
