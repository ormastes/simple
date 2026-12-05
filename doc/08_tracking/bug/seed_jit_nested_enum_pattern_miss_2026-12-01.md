# Bug: seed JIT misses a nested `Ok(JsValue.String(..))` pattern when several `JsValue` enums are co-compiled (2026-12-01)

Status: FIXED 2026-12-01 in the seed source (work/seed-jit-s2-20261201). The
`# ponytail:` workaround in
`src/lib/gc_async_mut/web/browser_session_runtime.spl` is removed, so the
nested form needs a seed built from this fix: redeploy the seed with the
change that restores it.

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

## Root cause and fix (2026-12-01)

The suspected cause was half right: the name is the problem, the variant
number is not (`String` is index 4 in all three enums).

- A co-compiled enum is registered under its flattened owner name
  (`__spl_flat_js_types_spl_<hash>__JsValue`). The constructor stamps the
  value with the hash of that name (`enum_runtime_type_id`).
- A top-level arm takes the enum id from the subject's static type
  (`enum_runtime_id_for_type`), so it expects the flattened name's id.
- A pattern nested in a payload took the id from the name written in the
  pattern (`enum_runtime_id_for_pattern`, `hir/lower/expr/control.rs`), the
  bare `JsValue`. `rt_enum_check_variant` fails when both ids are non-zero
  and differ, so the arm missed.

Fix: the nested arm takes the id from the payload slot's static type when
that type is an enum that declares the variant and is the named enum or its
flattened form (`enum_runtime_id_for_slot_pattern`). Any other slot keeps the
old id.

Evidence, base seed sha256 `b3286811f4c32916` against the fixed seed:

- The repro above: `nested MISS ...` then `nested ok ab`.
- `test/01_unit/compiler/driver/jit_nested_enum_pattern_co_compiled_spec.spl`
  (two modules each declaring `Jv`, fixture
  `test/fixtures/jit_nested_enum_pattern/`): 1 of 2 failed, then 2 of 2 passed.
- With the nested form restored, the compare app events suite
  (`browser_session_jit_click_spec`'s child command): `no page_button found`
  on the base seed, `VERDICT: PASS` on the fixed seed.
