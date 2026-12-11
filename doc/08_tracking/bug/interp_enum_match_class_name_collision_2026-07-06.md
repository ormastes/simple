# Interpreter: enum-variant match returns nil when a class shares the variant name (closure-dependent)

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- **Date:** 2026-07-06
- **Area:** interpreter (self-hosted deployed binary, interpret mode)
- **Severity:** high (silent nil poisoning, closure-dependent — passes in unit repros, fails in apps)

## Symptom

`capability_name(cap)` in `src/lib/common/ui/capability_policy.spl` returns nil
for `Capability.Color` (and only for `Color`) when executed inside the
`src/app/ui.browser/main.spl --open` import closure. The nil then crashes JSON
serialization with:

```
error: semantic: method `replace` not found on type `nil` (receiver value: nil)
```

Field-probe evidence from the app run (2026-07-06):

```
DBGPROBE: cap0 name=Mouse value=true
DBGPROBE: cap1 name=nil value=true      <- Capability.Color
DBGPROBE: cap2 name=Images value=true
DBGPROBE: cap3 name=Touch value=true
```

## Closure dependence (key evidence)

The identical call chain
(`web_render_capabilities_for_target(WEB_RENDER_TARGET_PURE_SIMPLE)` →
`semantic_ui_snapshot_from_state_with_capabilities` →
`semantic_ui_snapshot_to_json`) run from a SMALL standalone script returns
`name=Color` correctly and serializes fine. Only inside the browser app's
large import closure does the `Capability.Color` match arm miss. The browser
closure (unlike the small repro) imports several classes named `Color`
(ui color model / gpu engine2d), strongly suggesting the interpreter resolves
the qualified enum pattern `Capability.Color` against the wrong `Color` symbol
when both are in scope.

## Workaround in place

`src/lib/common/ui/semantic_contract.spl` /
`semantic_ui_capabilities_from_backend` guards the name with `?? ""` so a nil
capability name cannot crash `escape_json`. The Color capability then
serializes with an empty name — cosmetic loss, no crash. Remove the guard
comment reference when this bug is fixed.

## Repro

1. `SIMPLE_GUI=1 SIMPLE_EXECUTION_MODE=interpret SIMPLE_LIB=src bin/simple src/app/ui.browser/main.spl examples/06_io/ui/hello_web.ui.sdn --open --backend=metal` (before the workaround) — crash at `backend.spl` render_frame snapshot serialization.
2. Same functions from a minimal script — no crash, `name=Color` correct.

## Suspected fix area

Interpreter pattern resolution for qualified enum-variant patterns
(`Enum.Variant:` match arms) must resolve `Variant` within the enum's own
namespace before falling back to imported type names.

## New instance (2026-07-11): duplicate class NAMES across modules — `Logger`

Loading `app.io.mod` (→ `src/compiler/00.common/config.spl`, which constructs
its own `Logger(level: ...)`) together with the JS engine
(`std.js.engine.js_error.Logger`, fields `(name)`) in one interpreter graph
fails SEMANTIC analysis with `class Logger has no field named level` — the
compiler-config construction resolves against the js-engine Logger. Four
distinct `Logger` classes exist (`js_error`, `browser_engine/shared/logging`,
`common/web/logging`, compiler config); which one wins appears to be
load-order dependent. Workaround used in probes: avoid importing `app.io.mod`
into graphs that load the JS engine (raw `rt_file_read_text` extern instead).
Real fix should make interpreter class resolution module-scoped.


## Triage note 2026-11-25 (p2w2-aj)

**Disposition: SKIP — self-hosted interpreter pattern-resolution fix,
bootstrap-required; environment-blocked for verification.** The defect lives
in the self-hosted interpreter's qualified enum-variant pattern resolution
(suspected fix area per this record), i.e. `src/compiler/**` sources that the
pinned Rust seed never executes. The record's own evidence shows a minimal
script does NOT reproduce (closure-dependent), so the only meaningful repro is
the full `src/app/ui.browser/main.spl --open` GUI closure — not runnable on
this seed-only Windows host, and `bin/simple.exe test` additionally fails
repo-wide at HEAD with `unknown decorator '@representation_boundary'`.

Code-inspection state on release/1.0.0 HEAD:

- The symptom site is unchanged: `capability_name()` in
  `src/lib/common/ui/capability_policy.spl:117-121` still matches
  `Capability.Color: "Color"` against `enum Capability` in
  `src/lib/common/ui/capability.spl:3` — same shape as filed.
- The workaround guard is still in place: `semantic_contract.spl:293`
  (`val cap_name = capability_name(cap) ?? ""`), so the app cannot crash on
  this path today; only the cosmetic empty-name loss remains.
- The `Logger` duplicate-class-name instance (2026-07-11 section) is the same
  unresolved class — module-scoped interpreter class resolution is the real
  fix and is likewise bootstrap-gated.

Header (open, needs owner triage) is accurate. Remains OPEN for a
bootstrap-capable lane; a fix must be verified against the browser-app
closure, not a minimal script.
