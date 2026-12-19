# Native theme-package aggregate return becomes nil

## Triage 2026-11-25 (p2w4-ac lane, release/1.0.0)

Still OPEN and environment-blocked on this host. Re-ran the 2026-11-04
fixture `test/03_system/native/theme_package_aggregate_return.spl` under the
pinned seed interpreter (`SIMPLE_LIB=src bin/simple.exe run`): exits rc=42 as
the doc records — the interpreted lane stays green, which says nothing about
the native aggregate-return ABI defect. The actual repro requires a Stage 3
pure-Simple compiler driving `native-build` (command in the fixture section
below); no Stage 3 binary exists on this Windows host (pinned Rust seed
only, which additionally rejects `@representation_boundary` at release/1.0.0
HEAD), and building one (cargo/bootstrap) is out of lane scope. The
generated-snapshot startup bypass therefore remains in force. Status
unchanged: OPEN, awaiting a native-capable verification lane.

Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
boundary with the generated immutable `ThemeRenderSnapshot`.

## Reproduction

An exact-current pure-Simple Stage 3 driver successfully native-builds
`src/app/cli/theme_sync.spl` with the current host runtime providers. Running
the resulting native executable as:

```sh
build/aetheric-theme-sync-native compile-to-spl \
  --theme=aetheric_dark \
  --out=src/lib/common/ui/generated/aetheric_dark_theme_snapshot.spl
```

fails with `runtime error: field access on nil receiver`.

The hosted WM failed at the same boundary when
`install_default_host_wm_theme()` read
`load_default_theme_package().snapshot`. Extracting the returned package to an
owner-local value did not change the fault, so this is not a temporary-value
lifetime issue.

## Impact

- Native startup must not call `load_theme_package()` and then project the
  returned aggregate class.
- Native theme compiler execution cannot currently regenerate the tracked
  snapshot.
- Interpreted development tooling can still compile the folder package; the
  output remains the immutable production input for hosted and bare-metal
  startup.

## Required root fix

Add a focused native regression that returns the complete `ThemePackage`
aggregate across a module boundary and reads `snapshot`, `token_map`, and
`widget_css_by_name`. Trace HIR/MIR result ownership, class discriminants, and
native return ABI until all fields remain non-nil. Remove the generated
snapshot startup bypass only after that regression and the host launch both
pass.

## Owner-boundary diagnosis

The source declarations and package construction agree; this is not a theme
schema or constructor mismatch. `load_theme_package` constructs a complete
`ResolvedThemePackage` and returns the named local `pkg`, while
`load_default_theme_package` forwards that result across a module boundary.
Named class values lower as `MirTypeKind.Struct`, but the native call/return
path transports the result through the generic pointer/i64 ABI. Existing
return-type recovery already has special handling for lost declared result
types, so the first boundary to pin is MIR return/call-destination provenance,
before changing Cranelift ABI code.

The generated `aetheric_dark_theme_render_snapshot()` startup path is a
fail-closed production bypass, not proof that this bug is fixed: it returns a
direct aggregate literal and does not exercise the named-local package return
or the cross-module wrapper.

The minimal regression matrix must use two modules and project all three
nontrivial fields (`snapshot`, `token_map`, and `widget_css_by_name`) after:

1. a bare named-local tail expression;
2. an explicit `return pkg`;
3. a direct constructor tail; and
4. `load_default_theme_package()` forwarding the package result.

Inspect the HIR/MIR destination type and `Ret` operand in each row. A source
workaround that defaults nil fields, adds raw runtime aliases, or further
special-cases theme startup is explicitly rejected.

## Native repro fixture (2026-11-04)
Fixture: `test/03_system/native/theme_package_aggregate_return.spl` (expected rc 42; passes under seed interpreter).
Stage3 command:
```sh
env -u SIMPLE_BOOTSTRAP SIMPLE_NO_STUB_FALLBACK=1 <stage3-simple> native-build --entry test/03_system/native/theme_package_aggregate_return.spl -o /tmp/b && /tmp/b; echo rc=$?
```

## Triage 2026-11-26 (BF-5 lane, `origin/release/1.0.0`)

Still `OPEN` and blocked on `src/compiler/**` + a Stage 3 native-build host.
- Re-verified `test/03_system/native/theme_package_aggregate_return.spl` under `wa3_shared_bin\simple.exe` (`89b32c2e80d`) interpreter: exits `rc=42`.
- `src/os/compositor/host_wm_theme_bootstrap.spl` and `src/app/test/aetheric_host_web_gui_producer.spl` still use the `aetheric_dark_theme_render_snapshot()` startup bypass.
- Fixing the underlying `MirTypeKind.Struct` native aggregate return ABI across module boundaries belongs to `src/compiler/**` (untouched per BF-5 lane file ownership; `native-build` is also unavailable/unrunnable in this Windows Rust-seed-only lane, and app-side workarounds are explicitly rejected by this bug record).
