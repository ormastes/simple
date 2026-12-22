# rc.71 interpreter: an aliased import calls the importing module's own same-named function

- Status: fix-implemented-verification-pending (source on release/1.0.0 carries the change; no binary built from it was run for this record)
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe run`, Windows x86_64 (sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older)
- Separate from `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13`: the failing program below has no index store.

## Symptom

```
# inner.spl
pub fn gen(t: text) -> text:
    "inner:{t}"
# outer.spl
use app.al.inner.{gen as inner_gen}
pub fn gen(t: text) -> text:
    inner_gen(t)
```

`outer.gen` calls itself. With a depth counter it reached depth 4 and returned
its own guard value. Without the guard the process dies with exit 127 in Git
Bash and prints no message. Renaming the outer function to `gen2`, or importing
`inner.gen` directly, gives `inner:x`.

In the product, `src/app/ui.web/html.spl` has this shape for `responsive_css`
and `generate_css`. Measured from this repository on rc.71, with the 8 GB
process-tree cap:

- `app.ui.web.html.responsive_css(default_breakpoints())` exits with
  -1073741571 (0xC00000FD, stack overflow) and prints no error.
- The same call imported from `app.ui.web.html_css` returns 1051 characters.
- Importing `app.ui.web.html` without calling it loads normally.

## Cause

HIR keeps the physical name (`gen`) at the call site; only the scope key holds
the alias. The rc.71 interpreter looks the call up by physical name and finds
the importing module's own function first. The native-codegen form was
`aliased_import_shadowed_by_local_fn_native_codegen_2026-09-03` (closed).

## Workaround on rc.71

Import the implementing module directly, or give the wrapper a different name.

## State on release/1.0.0

`alias_target_module` (`interpreter_calls.spl:1550`) resolves by the call site's
symbol; rc.71 has no such function. Existing cover:
`interpreter_backend_cross_module_spec.spl`, group "HIR interpreter aliases
follow SymbolId authority". Not run here.
