# Parameter named `interface` is rejected as a common mistake

**Filed:** 2026-12-12 (seed redeploy review)
**Status:** verification_pending (source fixed 2026-12-12; awaits seed redeploy)
**Area:** parser common-mistake detector / stdlib

`src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl:32` uses
`interface` as a parameter name. Both the previous and the redeployed seed report
`Replace 'interface' with 'trait'` for it (8 occurrences in the
`compat_loader_local_reloc_target_spec` log on each seed). Either the detector should
only fire on a declaration keyword position, or the parameter should be renamed;
pick one and add a spec. Seen alongside the silent native-build failure
(`native_build_bootstrap_exits0_without_output_binary_2026-12-12`).

## Fix 2026-12-12 (work/sub4-nb-silent-20261212)

**Status:** verification_pending -- fixed in source (both front ends); the deployed seed binary still
emits the error until the next seed redeploy.

**Decision:** fix the detector, keep the parameter name. `interface` is not a
Simple keyword, so it is a legal identifier; only the TypeScript/Java
declaration shape `interface <Name>` is the mistake. The rule now needs a
positive Identifier lookahead -- the same principle the `namespace` and
`function` rules already use -- and keeps the dotted-path guard.

- Rust seed: `src/compiler_rust/parser/src/error_recovery.rs`
  (`detect_common_mistake_lookahead`, `interface` arm) + unit tests
  `test_interface_as_identifier_is_not_a_ts_mistake`,
  `test_ts_interface_declaration_still_detected`.
- Pure-Simple frontend: `src/compiler/10.frontend/core/common_mistake.spl`
  (`detect_common_mistake`, `interface` arm).
- Spec: `test/01_unit/compiler/parser/common_mistake_interface_identifier_spec.spl`.
- `src/compiler_rust/lib/std/src/parser/error_recovery.spl` holds only message
  strings (no detector), so it needs no change.

**Evidence (red -> green):**
- Simple spec on deployed seed `54d7f96f`: before the fix
  `outcome=ERROR executed=4 passed=2 failed=2` (parameter and argument shapes
  flagged); after `outcome=OK executed=4 passed=4`. Neighbouring
  `common_mistake_function_identifier_spec` 2/2 and
  `common_mistake_error_hint_spec` 11/11 still pass.
- Rust: `cargo test -p simple-parser --lib interface` with the old detector:
  `test_interface_as_identifier_is_not_a_ts_mistake ... FAILED`; with the fix
  the lib suite is `509 passed; 0 failed`. The 5 other failing parser
  integration tests (`test_python_def_detection`, two `unsafe`/`danger` block
  tests, `stage2_failure_consumers_parse_strictly` (env var not present),
  `test_multiple_decorators`) fail on code paths unrelated to this arm.
- Not verified end to end: no seed binary was rebuilt/deployed, so the
  "zero `Replace 'interface'` lines in a native-build log" check waits for the
  next seed redeploy.
