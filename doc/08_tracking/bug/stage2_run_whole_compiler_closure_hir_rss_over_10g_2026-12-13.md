# Stage 2 `run` of a spec that imports the whole compiler peaks above 10 GB

- **Id:** stage2_run_whole_compiler_closure_hir_rss_over_10g_2026-12-13
- **Status:** open
- **Severity:** P2 (breaks the 6 GB owner rule; such specs cannot run on Stage 2)
- **Found:** 2026-12-13, lane sub4-s2-leak, as the residual of
  `stage2_interp_copyout_spec_segv_over_8g_2026-12-13` (closed for the
  per-call interpreter garbage)
- **Binary:** Stage 2 `76a9ee98c22e620a` (release/1.0.0 + `ab8573c6001`),
  kept at `~/.claude/handover/sub4-20261213/stage2_ab8573c`

## Measurement

`<stage2> run <spec>`, `MemoryMax=10G`, one run at a time, `%M` from `/usr/bin/time`:

| spec | modules lowered | result | wall | peak |
|---|---|---|---|---|
| `interpreter_mut_param_copyout_spec` | 802 / 802 | rc 1, 0/50 | 919.3 s | 10,498,768 KiB |
| `interpreter_backend_index_store_owned_spec` | about 800 | rc 1, 0/4 | 886.8 s | 10,506,780 KiB |

Both runs lower every module, then stop in the first example on the
`me` struct-receiver refusal, which is tracked separately as
`backend_interp_me_struct_receiver_no_copy_back_2026-12-13`. Both peaks sit
at the 10G cap, so the uncapped peak is at least this high. The older Stage 2,
`23f794da`, peaked at 12.0 GB on the copy-out spec under a 20G cap.

Specs that import only the linker do fit in 6 GB on the same binary:
xray (296 modules) peaks at 5,641,844 KiB.

## Known terms (from the parent bug)

- HIR lowering in `run` mode grows RSS by about 6-7 MB per module, and the
  growth is monotonic. Every non-entry module also takes `unstub_reparse`
  (since `0c3ed11d681`).
- RSS jumps about 3 GB after HIR lowering ends, during the post-HIR passes and
  the start of interpretation.

`hir_phase_rss_slope_retained_bodies_2026-11-19` covers the same retention
class on the `native-build` MIR-shard path, and its fix (interface-only shard
HIR) does not apply to `run`. That is why this bug is filed separately.

## Logs

`~/.claude/handover/sub4-20261213/leak_s2_copyout_spec.{log,time}`, and the
`interpreter_backend_index_store_owned_spec` run in `leak_s2_summary.txt`.
