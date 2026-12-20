# Phase 3 source inventory omits the provider loader

- **Recorded:** 2026-11-30
- **Status:** Reproduced. The canonical Phase 3 build still needs qualification.
- **Host:** AArch64 Linux

## Reproduction

The canonical Phase 3a dynlib build from frozen release source
`3c72f2300a8c215015f79b0fd5b986084b57f0b6` exited 1 during preclosed source
admission. It used admitted Stage 2 producer SHA-256
`81213d00e5ed8e5236446ece0aeb6e94ca7882f5d7e34295415b4efaf2869a57`.

- Frozen source: `/home/yoon/dev/simple-processing-p3a-3c72.hZSFQZ/source`
- Build log: `/home/yoon/dev/simple-processing-p3a-3c72.hZSFQZ/attempt-dynlib/output/logs/stage3-a.log`, line 332
- Build log SHA-256: `5b258b50d39006c8685c88ea432d43d0295d8129c12245f056e1c06aa50ee598`

With the checkout prefix removed, the first diagnostic was:

```text
PRECLOSED_ALIAS_IMPORT_MISSING: src/app/cli/bootstrap_driver_provider_client_v1.spl|os.smf.provider_loader
```

## Cause

`src/app/cli/bootstrap_main.spl` imports the provider client, whose import
of `os.smf.provider_loader` resolves to `src/os/smf/provider_loader.spl`.
The closed Phase 3 build arguments, dry-run arguments, and host policy
inventory exclude `src/os`. The same inventory is present at release
commit `37eb3b1febb`. Runtime provider selection occurs after source admission.

An isolated native probe using the same producer and the real provider loader
included `src/os` in its closed entry roots. It compiled 29 modules and exited
0 after accepting a valid native path and rejecting an escaping path.
The probe receipt is
`/home/yoon/dev/simple-processing-p3a-3c72.hZSFQZ/bootstrap-provider-loader-source-evidence.sdn`.

## Required check

Verify that the canonical Phase 3 dry run, native host policy, and actual build
admit the same provider-loader closure while keeping optional GPU and plugin
sources outside the default host build. Run an isolated canonical Phase 3a
build with an admitted producer and require the resulting compiler to compile
a real Hello executable and that executable to run successfully. Preserve the
producer, input, link, and execution receipts.

The [Phase 4 source-root report](phase4_hir_shard_full_cli_closure_missing_src_os_root_2026-10-19.md)
covers a separate later check.
