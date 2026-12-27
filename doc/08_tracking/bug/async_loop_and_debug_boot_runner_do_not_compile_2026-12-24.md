# Two library modules do not compile natively

- Status: fixed (2026-12-27, wave3h)
- Severity: P3
- Found: 2026-12-24, macOS arm64, LLVM, with a program that only imports the module.

- `std.nogc_async_mut.ui.async_loop`: `enum match: pattern owner 'lib.common.ui.widget.UIEvent'
  does not match subject owner 'Option'`. Line 74 matches an optional event that was only
  compared with `nil`. That is not a presence guard in compiled code, where `None == nil` is
  false.
- `std.nogc_async_mut_noalloc.qemu.debug_boot_runner`: `enum match expression and retained
  Result/Optional declarations conflict`. The line was not located. The module also assigns
  optional values that were only compared with `nil`, near lines 464 to 515.

Use `if val` or `.is_some()` for the optional values.
