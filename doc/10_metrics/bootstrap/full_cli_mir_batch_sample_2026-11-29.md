# Full CLI MIR batch measurements, Linux ARM64, 2026-11-29

During Stage 2 compiler qualification, the file-worker ledger scheduled 4,265 modules with one admitted worker and a 64-module batch cap. The candidate source was `aa8d60bc6de`, containing the Stage 2 repairs at `47de557a346` and the explicit shard-child routing change. The workload was the full CLI build within the slim verification matrix. The process tree had a 63,500,000 KiB RSS limit.

| Completed MIR batch | Claimed and passed | Final staged progress marker (seconds) |
|---|---:|---:|
| 0 | 64 | 713.3 |
| 1 | 64 | 128.0 |
| 2 | 64 | 200.0 |
| 3 | 64 | 1,131.5 |

The elapsed values come from each worker's progress output. In batch 3 the worker reported a 330-module HIR closure. The interval ending at source-load completion was 24.1 seconds for 7,279 files. The following interval ending at parse completion was 101.2 seconds. These intervals include all work between progress markers.

During staged native compilation in batch 3, Linux smaps_rollup reported RSS of 13,285,224 KiB, PSS of 13,277,313 KiB, private dirty pages of 13,252,152 KiB and zero swap for the MIR child. This was a single process sample.

To reproduce the counts from a qualification run, use its verification/logs/compiler_cli_build.log. Group lines by the MIR worker completion marker and read claimed, passed and sealed_failed from each marker. For the elapsed column use the last native_staged progress marker in the same interval. For the memory sample read /proc/PID/smaps_rollup on the active MIR child and record the process start ticks.

These four batches cover 256 modules. Full qualification, a same-host parent comparison, and a known-good historical baseline require separate results. The data establish neither a speedup nor a full-build duration.
