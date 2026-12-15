# interpreter_copyout_specs_near_6gb_2026-12-15 — two interpreter specs run at 5.75-5.84 GB on self-hosted Stage 2

**Severity:** P2 (near-miss under the owner's "> 6 GB build RSS is a bug" rule, 2026-12-07)
**Status:** open
**Found by:** Fable perf/mem audit follow-up, 2026-12-15

## Measurement

Self-hosted Stage 2 `run <spec>` on aarch64 (evidence dir
`~/.claude/handover/sub4-20261213/s2new_23dd474/`; `ctlspec_*` = release-control
binary, plain = candidate `stage2_23dd474`), `/usr/bin/time` max RSS. Those runs
were capped at `MemoryMax=10G` (`chain_23dd474.sh`), not 6G:

| spec | binary | wall | max RSS | exit |
|---|---|---|---|---|
| `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` | release control | 1165 s | 5,836,656 KiB | 1 |
| same | 23dd474 | 1203 s | 5,821,660 KiB | 1 |
| `test/01_unit/compiler/backend/interpreter_transfer_err_exit_spec.spl` | 23dd474 | 1268 s | 5,752,872 KiB | 1 |

Both specs spend ~1150-1260 s in `phase=hir` of the in-process build of their
import closure, then die on the same unrelated failure:

```
unbound extern function: rt_dict_contains (no runtime binding) at :12:8
```

so they never reach an example. Once that extern is bound, the examples
themselves will run on top of a ~5.8 GB base, likely crossing 6 GB.

Same class, 2026-12-15: the first version of
`test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl`
(imported frontend + HIR + MIR lowering) run with `stage2_relctl_7a44eb2 run` under
`systemd-run --user --scope -p MemoryMax=6G` was OOM-killed in `phase=hir` after
~10 min (3.7 GB at 123/580 modules; kernel memory-cgroup OOM on the scope, PID
2331601, peak not recorded) -- the class already crosses the cap. That spec
was rewritten as a subprocess `native-build` probe importing only `std.spec`
and `std.io_runtime`: 60 s, 1.04 GB max RSS on the same binary. The same
rewrite (shell out to `SIMPLE_BIN native-build` instead of importing the
compiler closure) is the cheapest route for the two specs above.

## Why it matters

The 6 GB cap is the host contract for one build/test unit (cgroup
`MemoryMax=6G`). Two specs sitting within 3-5 % of it will flip to OOM on a
small import-closure growth, and the time (~20 min each) is dominated by HIR
lowering of the compiler closure, not by the code under test.

## Next steps

1. Bind (or route) `rt_dict_contains` for the self-hosted `run` lane so the
   specs execute.
2. Profile the HIR phase of these two specs (which modules dominate RSS); the
   specs import `compiler.*` backend modules wholesale.
3. Narrow the imports or split the specs so each stays well under 6 GB, or fix
   the HIR retention that makes the closure cost ~5.8 GB.
