# UI backend factory verification

Linux x86-64 at `249d70dba4d7fb8698e431cfd01c3bca74358da8`. The repository scan uses the unchanged isolation baseline.
The compiler-library interpreter exercised software readback and device failure paths.
Successful hardware rendering and the rebuilt native CLI remain unverified.

## scripts/check/check-ui-backend-isolation.shs

Runner SHA-256 `073dd84d47cc59f6950bea74216c6c53f627e5c2bf906aee0ef981fb84a44b02`

```text
PASS — check-ui-backend-isolation: selftest fixtures correct
ui_backend_isolation_checked=590
ui_backend_isolation_baselined=26
ui_backend_isolation_current=26
ui_backend_isolation_new=0
ui_backend_isolation_ok=true
PASS — 590 UI files checked, 0 new violations
```

## test/01_unit/app/browser/browser_vulkan_readback_spec.spl

Runner SHA-256 `8e7fa9077234e0086ef2a2a3ff7af6bfce97563d0d2f2c4c377fb154fbe63217`

```text
  ✓ returns the original pixels and the exact initialization failure for an invalid extent
  ✓ preserves the pixel limit diagnostic before acquiring a device
2 examples, 0 failures
```

## test/01_unit/app/browser/scene_surface_setup_spec.spl

Runner SHA-256 `8e7fa9077234e0086ef2a2a3ff7af6bfce97563d0d2f2c4c377fb154fbe63217`

```text
  ✓ returns a writable software surface with the requested extent
  ✓ retains Vulkan diagnostics when the extent is invalid
2 examples, 0 failures
```

## test/01_unit/app/browser/metal_scene_setup_spec.spl

Runner SHA-256 `8e7fa9077234e0086ef2a2a3ff7af6bfce97563d0d2f2c4c377fb154fbe63217`

```text
  ✓ retains the platform failure on the uninitialized surface
1 example, 0 failures
```
