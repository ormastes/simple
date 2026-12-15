# seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15 — seed `native-build` of a plain fixture fails link on `mcdc_static_probe_configure_bytes`

**Severity:** P1 (blocks the seed redeploy; every seed native probe spec fails closed)
**Status:** open (not fixed in this lane)
**Found by:** site-J lane (`work/audit-followups-20261215`), 2026-12-15
**Related:** `native_entry_closure_preclosed_walk_omits_mcdc_static_probe_owner_2026-11-12` (same undefined symbol under `SIMPLE_MCDC_MODE=on`, fixed in the walker then; here MC/DC was not requested)

## Binary

`~/.claude/handover/sub4-20261213/seed_efa9a1bacafe`, Rust seed built from
release/1.0.0 `efa9a1bacafe`, sha256 `fec6b1562a5c8773…`, aarch64. The older
`seed_rel16705` built and ran the same fixture (343 s, 2,624,348 KiB).

## Command

cwd `/home/yoon/dev/simple-sub4-audit` (release/1.0.0 `efa9a1bacaf` + site-J lane):

```
systemd-run --user --scope -q -p MemoryMax=6G nice -n 19 /usr/bin/time -f "%e s %M KiB" \
  env SIMPLE_BIN=<seed> <seed> test test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl
# the spec runs: env SIMPLE_BOOTSTRAP=1 <seed> native-build --source <dir> --entry <dir>/repro.spl \
#   --entry-closure -o <dir>/repro.bin
```

## Observed

324 s, 2,661,092 KiB max RSS, exit 1. The seed runs the checkout's
pure-Simple `src/app/cli/native_build_main.spl`, logs HIR errors and demotes
that module to the interpreter:

```
error: semantic: src/app/cli/native_build_main.spl: HIR lowering: ... E-OPTION-ARG: argument 3 of
  compile_source_inventory_publish_read_base_v1 expected CompileSourceInventoryReadV1, found CompileSourceInventoryReadV1? without a presence guard
  (also scv_compile_snapshot_acquire_layout_cost_v1 arg 4, _mir_hir_project_verified_module_in_owned_scope_v1 arg 6;
   the last also in native_build_worker.spl)
[jit-fallback] ... cannot infer field type while lowering compile_portable_text_fragment_v1: struct 'ANY' field 'message'
  [in src/app/cli/native_build_main.spl]: whole module dropped to the interpreter
```

Codegen of the one entry module succeeds. The link step prints only
`[LLVM-LINK] failed link inputs retained for replay (2 runtime objects)`. When
the retained link command is replayed from the checkout root, it gives:

```
ld.lld: error: undefined symbol: lib.nogc_sync_mut.mcdc.static_probe.mcdc_static_probe_configure_bytes
>>> referenced by ...site_j_mut_sibling.repro.spl ... (__simple_main)
```

`__simple_main` references the MC/DC probe owner, but the closure does not
link it, even though MC/DC was not requested. The link-failure text never
reaches the build log, which shows only "failed link inputs retained".

## Logs

`/home/yoon/.claude/handover/sub4-20261213/sj_seed_findings/`: `threads_default_spec.log`, `threads_default_build.stderr.log`,
`threads_default_build.stdout.log`, `threads_default_link_command.txt`
(replay from the checkout root), `repro.spl`.

## Next steps

1. Why `__simple_main` calls `mcdc_static_probe_configure_bytes` with MC/DC
   off, and why the entry closure omits its owner.
2. The E-OPTION-ARG / ANY-field HIR errors on `native_build_main.spl` under
   this seed (the module falls back to the interpreter).
3. Surface the lld error in the build log instead of only "retained for replay".
