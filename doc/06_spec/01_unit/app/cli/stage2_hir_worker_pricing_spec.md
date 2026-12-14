# Stage-2 `compiler_cli_build` Linux HIR Worker Pricing (`TODO 881`)

**Source Spec:** [stage2_hir_worker_pricing_spec.spl](../../../../../test/01_unit/app/cli/stage2_hir_worker_pricing_spec.spl)
**Covers:** `scripts/bootstrap/lib/product-frontend-policy.shs`, `src/app/cli/shard_mem_clamp.spl`
**Tracks:** `TODO 881`

## Overview

In per-file worker mode (`SIMPLE_FILE_WORKERS=1`), `compiler_cli_build` workers do not hold the full closure HIR and measured 12004–12111 MiB RSS peak. Pricing Linux per-file HIR workers at `13107200` KiB (`12.5 GiB`) admits `2` concurrent workers under a `44000000` KiB 60%-usable tree share while preserving the `31457280` KiB (`30 GiB`) whole-closure pricing when `SIMPLE_FILE_WORKERS=0`.

## Scenarios

1. **Per-File Pool Admission (`SIMPLE_FILE_WORKERS=1`):** Confirms `SIMPLE_HIR_SHARD_WORKER_KB=13107200` and `shard_threads_cap_for(2, 13107200, 44000000) == 2`.
2. **Two-Pass Preservation (`SIMPLE_FILE_WORKERS=0`):** Confirms whole-closure HIR pricing stays `31457280` (`shard_threads_cap_for(2, 31457280, 44000000) == 1`).
