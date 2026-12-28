# Compiler and runtime findings from the Simple Office desktop (2026-12-28)

**Status:** open. Measured on the Rust seed at `48e665c380`, macOS arm64, except
where noted. Simple Office no longer depends on 1 to 5. 6 to 8 block a standalone
program.

1. **`d = d.remove(k)` empties the dict in JIT code.** The interpreter keeps the
   other entries. In place, `d.remove(k)` is right in both. In Sheets, clearing
   one cell erased the whole sheet. Reproducer: a class with a
   `Dict<text, Cell>` field and `me.cells = me.cells.remove(key)`. Same root as
   `dict_remove_return_value_differs_native_vs_interpreter_2026-09-13.md`.
2. **`return Some(x)` is accepted in a function declared to return `T`**, and the
   caller then reads a wrong value. RAND, TODAY and RANDBETWEEN failed this way.
   It should be a compile error.
3. **The seed rewrites its host CPU config file on many calls.**
   `rt_utf8_validate` -> `active_simd_tier` -> `host_cpu_config` ->
   `write_config`. It took 19% of main-thread samples while typing in Word.
   `SIMPLE_SIMD_TIER=neon` avoids it. Why the cached value is not reused was not
   checked.
4. **Cranelift `native-build` with the self-hosted Stage 2 compiler failed after
   52 minutes** on 11 modules: a verifier error (f64/f32) in
   `dom_color.parse_hsl_func_checked`, and "imported non-public module static
   requires visibility-preserving accessor support" in `dom_identity_index` and
   web layout modules. `backend_cuda` and `backend_webgpu` failed as well.
5. **Build workers run as `simple run src/app/cli/native_build_worker.spl`**, so
   `pkill -f "simple run src/"` kills them. Stop test windows by PID.

## Standalone (LLVM native) build, later on 2026-12-28

Compiler: self-hosted Stage 2 from the rc15 bootstrap (2026-12-24, compiler sha256
`0f931055a033`), `native-build --backend llvm --runtime-bundle core-c-bootstrap`.
All 797 modules compiled in about 100 minutes with no compile error (peak RSS
28.7 GB). The program is not usable yet, because of findings 6 to 8. A newer
compiler was not tried.

6. **The link needs a torch provider.** `std.linalg` imports
   `torch.dyn_sffi_ops`, and Sheets uses `std.linalg` for MMULT, MDETERM and
   MINVERSE. `core-c-bootstrap` defines none of the 8 symbols that remain
   (`rt_torch_available`, `rt_ps_torch_tensor_from_data`,
   `rt_torch_copy_data_to_cpu`, and `rt_torch_torchtensor_{free,inverse,linalg_solve,matmul,numel}`).
   For diagnosis only, the link was completed with an object in which
   `rt_torch_available` returns false and the others abort.
7. **Passing a record to a method frees the caller's list.** The office program
   dies with SIGSEGV at startup, after `rejected invalid array handle` in
   `ExtensionHost._register_context`. The fixture below prints
   `total 600 kept 600` on the seed JIT and `total 600 kept 0` natively, with
   the same runtime message. Without the `self.adjust(ctx, 1)` call it keeps
   all 600. Returning a new record in place of `return ctx`, or using no
   duplicate event, changes nothing. With `rt_array_free` patched to return at
   once, the office program starts and serves its UI in about 1 second, so no
   other fault blocks startup.
8. **Records passed by value are deep-copied on every call.** With that patch, one
   UI update took up to 3.5 s. A sample showed almost all main-thread time in
   `office.desktop.state.field_get`, which reads one text field but contains 55
   `rt_array_new` calls to copy its `OfficeNativeState` parameter. Related:
   `native_struct_arg_per_call_leak_2026-12-01.md` and
   `db/native_record_element_binding_shares_2026-12-23.sdn`.

Fixture for finding 7 (builds in about 30 s):

```simple
struct Ctx:
    name: text
    subs: [text]
    keys: [text]

struct Entry:
    owner: text
    ctx: Ctx

fn ctx_new(id: text) -> Ctx:
    Ctx(name: id, subs: [], keys: [])

fn ctx_subscribe(ctx: Ctx, event: text) -> Ctx:
    var subs: [text] = []
    for existing in ctx.subs:
        if existing == event:
            return ctx
        subs.push(existing)
    subs.push(event)
    Ctx(name: ctx.name, subs: subs, keys: ctx.keys)

class Host:
    entries: [Entry]
    total: i64

    me adjust(ctx: Ctx, delta: i64):
        for event in ctx.subs:
            self.total = self.total + delta

    me register(name: text, events: [text]):
        var ctx = ctx_new(name)
        for event in events:
            ctx = ctx_subscribe(ctx, event)
        self.adjust(ctx, 1)
        self.entries.push(Entry(owner: name, ctx: ctx))

fn main():
    var h = Host(entries: [], total: 0)
    var i = 0
    while i < 200:
        h.register("ext" + i.to_text(), ["a", "b", "a", "c"])
        i = i + 1
    var n = 0
    for e in h.entries:
        n = n + e.ctx.subs.len() + e.ctx.keys.len()
    print("total {h.total} kept {n}")
```
