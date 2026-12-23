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

Status: VERIFICATION_PENDING (held 2026-12-23, vpclean-l1). Stage 2 now returns the cross-module package correctly. Missing: Stage 3 and a native build of theme_sync. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

Previous status: VERIFICATION_PENDING (P2) — 2026-12-20 wave-c2a: 2-module native Stage-2 reproducer proved 70.backend return ABI is intact (rc=42 with SIMPLE_UNIT_TLDR_IMPORTS=0); cross-module offset-0 fallback traced to pre-621acf7a444 struct UnitTldrPlanV1 in Dec-18 Stage-2, awaiting rebuilt Stage-2/Stage-3 confirmation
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

## 2026-12-20 — Wave C2-A Root-Cause Proof & 2-Module Cross-Module Regression (`linux_aarch64_gb10`, `source_sha=301a29b2b83038ba1beaeb78c502125b5f8f57ad`)

- Added 2-module cross-module regression fixture `test/fixtures/native_theme_pkg/pkg_provider.spl` + `test/fixtures/native_theme_pkg/cross_module_entry.spl` and system spec `test/03_system/native/theme_package_cross_module_return_spec.spl` covering all 4 return shapes (`load_pkg_bare_local_tail`, `load_pkg_explicit_return`, `load_pkg_direct_ctor_tail`, and `load_default_theme_package_forwarded`) while projecting `snapshot`, `token_map`, `widget_css_by_name`, and `source_paths`.
- Verified on Rust seed (`sha256:c5c106ccbc9713b42eae4bc49d45678c3dca7bf89cf011b40e7d98d608871b23`):
  - `test/03_system/native/theme_package_cross_module_return_spec.spl`: `4/4 PASS` (`304ms`)
  - `test/01_unit/compiler/50.mir/aggregate_return_call_dest_type_spec.spl`: `5/5 PASS` (`7461ms`)
- Verified natively via Dec-18 Stage-2 LLVM (`/tmp/p1-boot-s2/stage2/aarch64-unknown-linux-gnu/simple`, `sha256:d49786bf6ddd84545a3ca1f4467f0acb09c155fa3b179a853b0f0e1b899edb4f`) under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`:
  - 1-module `test/03_system/native/theme_package_aggregate_return.spl`: built in `12.14s` (`2,064,320 KiB` max RSS) -> **`rc=42`**.
  - 2-module `test/fixtures/native_theme_pkg/cross_module_entry.spl`:
    - Default `SIMPLE_UNIT_TLDR_IMPORTS=1` (`27.26s`, `5,069,608 KiB` max RSS): exited **`rc=11`** (`fail_bare_local_tail`).
    - `llvm-objdump -d` and `SIMPLE_MIR_FIELD_TRACE=1` proved `70.backend` `calling_convention.spl` / `_MirToLlvm/core_codegen.spl` return ABI is **intact**: `load_pkg_bare_local_tail` allocates `rt_alloc(48)`, writes all 6 fields at `[x0, #0x00..#0x28]`, and returns `x0` unchanged; instead, Dec-18 Stage-2's `unit-tldr` lane logged `[unit-tldr] import interface-hir loads=0` and `[field-idx-fallback0]` on every imported class field projection, reading offset `0` (`[x8]`) because `UnitTldrPlanV1` and `UnitTldrSurfaceIndexV1` in `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl` were pre-`621acf7a444` value `struct`s in the Dec-18 Stage-2 binary (already converted to `class` on `2026-12-19` in commit `621acf7a444`).
    - Rebuilding the exact same 2-module `cross_module_entry.spl` on Dec-18 Stage-2 LLVM with `SIMPLE_UNIT_TLDR_IMPORTS=0` (`24.40s`, `4,254,588 KiB` max RSS) **PASSED all 4 cross-module aggregate return shapes natively (`rc=42`)**!
- Kept `src/os/compositor/host_wm_theme_bootstrap.spl` last-resort `aetheric_dark_theme_render_snapshot()` fallback in place and transitioned `open` -> `verification_pending` awaiting a rebuilt post-`621acf7a444` / post-PR-#18687 Stage-2/Stage-3 binary to confirm default `unit-tldr` and native `src/app/cli/theme_sync.spl` before retiring the startup fallback. Evidence: `doc/08_tracking/evidence/wave_c2a_2026-12-20.md`.
