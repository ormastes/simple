# Bug: seed JIT misses a nested `Ok(JsValue.String(..))` pattern when several `JsValue` enums are co-compiled (2026-12-01)

Status: OPEN (P1). A workaround is in place at
`src/lib/gc_async_mut/web/browser_session_runtime.spl`; it is marked
`# ponytail:`.

## Repro

The seed is `/home/yoon/.cache/cargo-target-gpu-w4/release/simple`
(63259176 bytes, `--features vulkan,cuda`). Run this file with `<seed> run`:

```
use std.js.types.js_types.{JsValue}
use std.nogc_sync_mut.js.engine.runtime.{JsRuntime}
use std.nogc_sync_mut.js.engine.js_error.{JsLogger}

fn main() -> i64:
    var rt = JsRuntime.new_browser(JsLogger.error_logger("probe"))
    match rt.eval("'a' + 'b'"):
        Ok(JsValue.String(v)): print "nested ok {v}"
        Ok(other): print "nested MISS {other}"
        Err(_): print "nested err"
    0
```

It prints:

```
nested MISS __spl_flat_js_types_spl_d68e3e5cbaaf92e7__JsValue::String(ab)
```

The value is a `JsValue.String`, but the nested arm does not match it.

- **Import path does not matter.** The result is the same whether the file
  imports `JsValue` through `std.js.types.js_types`, `lib.js.types.js_types`,
  `std.common.js.types.js_types` or `std.nogc_sync_mut.js.types.js_types`.
  - The first two give the same flat type as the value (`d68e3e5cbaaf92e7`).
  - The arm misses even then.
- **Binding first works.** `Ok(x)` followed by `match x: JsValue.String(v)`
  matches.
- **A lone `JsValue` works.** The nested pattern also matches when only one
  `JsValue` enum is in the program. Examples are a local `fn` returning
  `Result<JsValue, text>`, or the `JsBrowserResult<JsValue>` alias.

## Where it bit

`BrowserSession` runtime initialization (`browser_session_runtime.spl`):

- The check matched `Ok(JsValue.String(value))`.
- Under JIT every scripted page then failed with "browser runtime
  initialization returned invalid result".
- The page rendered as `about:blank`, and the compare app's ev01 click found
  no `page_button`.

## Suspected cause

The tree has three `JsValue` enums:

- `src/lib/js/types/js_types.spl`
- `src/lib/common/js/types/js_types.spl`
- `src/lib/nogc_sync_mut/js/types/js_types.spl`

The likely cause is that the seed's lowering of a pattern nested in a
payload resolves `JsValue` by its bare name. It then tests the tag against a
different co-compiled enum than the one the scrutinee's payload has.

## Acceptance

- The repro prints `nested ok ab` under `run` (JIT).
- The `# ponytail:` workaround in `browser_session_runtime.spl` is restored
  to the nested form.
- `test/03_system/app/simple_web/feature/browser_session_jit_click_spec.spl`
  stays green.
