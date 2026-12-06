# Slim stage2 native-build link omits runtime object providing rt_package_chmod

**Status:** OPEN — repro'd 2026-12-06 on `release/1.0.0` + Phase 1 pilot branch (work/nogc-async-phase1-file-pilot-20261206)
**Severity:** Blocking for standalone test-runner/CLI builds with a slim stage2 compiler; workaround exists (manual archive on the link line)
**Path:** `bug` track.

## Symptom

`native-build` of `src/app/test_runner_new/main.spl` (and of the full CLI entry
`src/app/cli/_CliMain/main_and_help.spl`) with the slim stage2 bootstrap
compiler fails at link:

```
[LLVM-LINK] error: link_to_native failed: cc linking failed: ld.lld: error: undefined symbol: rt_package_chmod
error: extern fn rt_package_chmod is declared but not implemented anywhere -- declared at src/lib/nogc_sync_mut/io/file_ops.spl:69
[LLVM-LINK] failed link inputs retained for replay (2 runtime objects)
```

Reproduced with and without `--entry-closure` (228 module objects + only
**2 runtime objects** on the retained link line).

## Evidence the provider exists

- C definition: `src/runtime/runtime_core_host_services.c:164`
  (`rt_package_chmod(const uint8_t*, uint64_t, int32_t)`).
- `nm` finds `T rt_package_chmod` in the phase2 runtime capsule's
  `libsimple_native_all.a` and in both `libsimple_runtime.a` builds under the
  stage2 cargo target dir.
- The pure-Simple compiler knows the symbol:
  `src/compiler/50.mir/text_extern_abi.spl:90` (ABI case) and
  `src/compiler/70.backend/backend/runtime_compiler.spl:1315`
  (`runtime_core_host_services` in the runtime C unit list).

## Repro

```sh
S2=<stage2>/simple   # slim bootstrap compiler (compile/native-build only)
SIMPLE_NATIVE_BUILD_CACHE_DIR=<cache> "$S2" native-build \
  --source src/compiler --source src/app --source src/lib \
  --entry src/app/test_runner_new/main.spl --output build/spec-runner/simple_test_runner
# -> ld.lld: error: undefined symbol: rt_package_chmod
```

## Workaround (verified)

Replay the retained link command with the capsule archive appended:

```sh
sh -c "$(cat build/spec-runner/simple_test_runner.simple-native-build-*.tmp.link-command.txt) \
  <stage2-storage>/phase2-runtime-capsules/<hash>/libsimple_native_all.a"
# links clean; the produced runner executes
```

So the module objects are fine; the runtime-object **selection** for the link
line misses the `runtime_core_host_services` object (only 2 runtime objects
are admitted). The stage2 compiler's own bootstrap link does not hit this
because it links the full runtime archive.

## Suspected area

Object-level runtime selection in the slim native-build link path
(`driver_aot_native_output.spl` / runtime object spool attribution): the
extern-need → runtime-object map does not attribute `rt_package_chmod` to
`runtime_core_host_services.o` for this closure, or the spool for that unit
was not consulted. Note `rt_package_chmod`'s text ABI is special-cased in
`text_extern_abi.spl` (ptr+len expansion) — worth checking whether the
selection key uses the pre-expansion or post-expansion symbol shape.

## Notes

- Found while building the Phase 1 spec runner for the nogc async backend
  migration (doc/03_plan/nogc_async_backend/phase1_file_pilot.md). Not caused
  by that change: the symbol, C provider, and ABI tables all predate it; the
  pilot diff touches none of the link machinery.
- `seed_extern_registry_baseline.txt` does not list `rt_package_chmod`
  (seed-side registry; the failing lane is the pure-Simple compiler).
