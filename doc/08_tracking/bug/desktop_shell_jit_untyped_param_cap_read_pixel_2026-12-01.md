# Desktop shell cannot JIT: untyped `backend` param in glass_dispatch (2026-12-01)

**Status:** open. **Seed:** `bin/local/simple` sha256 db800f2d82523104 (vulkan,cuda).
**Found by:** frame-memory callers lane (`work/gpu-frame-memory-callers-20261201`).
**Lane:** separate (seed JIT lowering / os.compositor typing) — not chased here.

## Symptom

Any program importing `os.desktop.shell` drops the whole module to the
interpreter under the seed JIT; with `SIMPLE_JIT_STRICT=1` it is a hard error:

```
error: SIMPLE_JIT_STRICT: HIR lowering error: Unsupported feature: cannot infer
field type while lowering cap_read_pixel: struct 'ANY' field 'width' [...];
refusing to fall back to the interpreter
```

## Minimal repro

```simple
use os.desktop.shell.{DesktopShell}
fn main():
    print "ok-shell"
```

`SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 bin/local/simple run repro.spl` -> exit 1.

## Cause

`src/os/compositor/glass_dispatch.spl:10` `fn cap_read_pixel(backend, x: i32, y: i32)`
(and its siblings `cap_blend_rect`, ...) take `backend` with no type, so the
JIT lowers it as `ANY` and cannot resolve `backend.width`.

## Impact

The desktop shell's per-frame memory cannot be measured or bounded under the
JIT, so no RSS spec for `DesktopShell.render_baremetal_frame` exists yet.

## Fix direction

Give `backend` a concrete type (or a trait bound) in glass_dispatch.spl — the
`any`/untyped-param rule also forbids it outside unsafe — or make the seed
report the untyped param at the definition rather than at module lowering.
