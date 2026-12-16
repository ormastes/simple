# Board Vulkan provider group verification

Linux x86-64 compiler-library interpreter at 253b141b091e8cd807fbfeba5f6871524c2d7668. The changed historical
relabeling test failed before the fix. All eight archived providers now
qualify individually, with three distinct historical groups. Installed
Intel and lavapipe ICDs share Mesa. glslang is a compiler reference.
No second live Vulkan driver source or deployed TestDB run is claimed.

## test/01_unit/os/vulkan/provider_inventory_spec.spl

Runner SHA-256 `8e7fa9077234e0086ef2a2a3ff7af6bfce97563d0d2f2c4c377fb154fbe63217`

```text
  ✓ admits every archived provider independently and deduplicates the full selection
1 example, 0 failures
```

## test/01_unit/os/vulkan/provider_inventory_spec.spl

Runner SHA-256 `8e7fa9077234e0086ef2a2a3ff7af6bfce97563d0d2f2c4c377fb154fbe63217`

```text
  ✓ ignores relabeled and unverified providers when counting pinned historical references
1 example, 0 failures
```

## test/01_unit/os/vulkan/provider_packaging_provenance_spec.spl

Runner SHA-256 `8e7fa9077234e0086ef2a2a3ff7af6bfce97563d0d2f2c4c377fb154fbe63217`

```text
  ✓ counts installed Mesa ICDs as one driver and glslang as a separate compiler reference
  ✓ rejects a shared Mesa provider relabeled as independently sourced
2 examples, 0 failures
```
