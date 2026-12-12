# Parameter named `interface` is rejected as a common mistake

**Filed:** 2026-12-12 (seed redeploy review)
**Status:** open
**Area:** parser common-mistake detector / stdlib

`src/lib/nogc_sync_mut/io/linux_installed_supervisor_abi_v1.spl:32` uses
`interface` as a parameter name. Both the previous and the redeployed seed report
`Replace 'interface' with 'trait'` for it (8 occurrences in the
`compat_loader_local_reloc_target_spec` log on each seed). Either the detector should
only fire on a declaration keyword position, or the parameter should be renamed;
pick one and add a spec. Seen alongside the silent native-build failure
(`native_build_bootstrap_exits0_without_output_binary_2026-12-12`).
