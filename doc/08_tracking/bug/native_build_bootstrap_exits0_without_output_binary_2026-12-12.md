# native-build with SIMPLE_BOOTSTRAP=1 exits 0 without writing the output binary

**Filed:** 2026-12-12 (seed redeploy smoke test)
**Status:** verification_pending (root cause fixed 2026-12-12)
**Area:** seed native-build driver

A hello-world `native-build -o <out>` run with `SIMPLE_BOOTSTRAP=1` exits with
status 0 but no file exists at `<out>`. Reproduces identically on the previous
seed (sha256 `c51f0410...`, rev `02c60c366cd`) and the redeployed seed (sha256
`54d7f96f...`, rev `2bf12145c3f`), so it predates the redeploy. The log shows a
JIT demotion, a fallback to the interpreter, and `Replace 'interface' with 'trait'`
errors (see `interface_param_name_flagged_as_common_mistake_2026-12-12`).

A build that produced no artifact must fail (non-zero exit with the reason), never
report success. Smoke logs: `/tmp/claude-1000/s/990268352579/scratchpad/sub4seed/`
(scratch, may be gone).

## Root cause and fix 2026-12-12 (work/sub4-nb-silent-20261212)

**The exit status was never lost; the build was never attempted.** The JIT
demotion and the `interface` errors are not causal.

`native_build_try_preclosure_warm_v1` (`src/app/cli/native_build_main.spl`)
returns `0` for "warm receipt restored the exact artifact" and `-1` for "miss,
run the worker". Its miss path ended:

```
    native_build_env_restore_v1("SIMPLE_BINARY", old_simple_bin)
    -1
```

Under the 2026-11-29 owner decision (same-indent leading-operator lines
continue the previous expression; see
`parser_same_indent_leading_operator_continuation_2026-08-17`) that parses as
`native_build_env_restore_v1(...) - 1`. The restore call yields the bool from
`env_set`/`env_unset`, so the tail evaluated to `true - 1 == 0`.
`_run_native_build_entry_inner_v1` read that 0 as "restored" and returned 0
without calling `run_native_build_worker`. Every cold build therefore exited
0 with no artifact and no message.

Evidence: interpreter call trace (`SIMPLE_INTERPRETER_CALL_TRACE`) showed
`native_build_warm_try_early_restore_v1` miss, then `_native_build_args_handoff_key_v1`
(the miss tail), then exit, with no `run_native_build_worker`. A debug print gave
`warm_rc=0`. A minimal repro on seed 54d7f96f: `fn g() -> bool: true`;
`fn f() -> i64:` / `g()` / `-1` returns `0`.

**Fix:**
1. The tail is now `return -1`.
2. Fail closed: the restored branch returns 0 only if the artifact at
   `early.state.output_path` exists. Otherwise it prints
   `[native-build-warm] restore reported success but no artifact at '<path>'; running the full build`
   and falls through to the worker.

**Red -> green** (seed 54d7f96f, `SIMPLE_BOOTSTRAP=1`, MemoryMax cgroup):
- Red: `native-build /tmp/.../hello.spl -o hello.bin` gave rc=0 and no file.
- After the fix, the same command gives rc=1 with
  `SCV-E-ADMISSION: source-inventory-scope-unsupported (entry and --source dirs must live under the git checkout root ...)`.
  The real refusal is now reported instead of a silent success. An entry
  outside the checkout is not admitted by design.
- Green: entry `test/zz_nb_scratch/hello.spl` (inside the checkout) gives rc=0
  after about 23 min (interpreted coordinator plus SCV cold-init over 108k
  files). It writes a 25 KB executable that prints `hello` and exits 0.
- Rerun after deleting the output: the artifact is recreated (rc=0, the binary prints `hello`). A missing output never reads as success.

## Same-class hazard elsewhere (not fixed here, heuristic scan)

A line `-<expr>` at the same indent as the previous line glues onto that line.
Repro on seed 54d7f96f:
- `if b >= 97 and b <= 102: return b - 87` / `-1` gives `hex(97) == 9` (it should
  be 10), and the fall-through returns nil.
- A docstring followed by `-1` fails with `cannot convert string to int`.

Candidate sites, from an awk scan of `src/` that is not exhaustive. Each
should become `return -1` / `return -(...)`:
- inline-if before `-1`: `src/compiler/80.driver/driver_build/unit_offload_classifier_v1.spl:228`,
  `src/lib/gc_async_mut/gpu/browser_engine/script/dom_api.spl:647`,
  `src/lib/nogc_sync_mut/web_framework/form_parser.spl:265`,
  `src/lib/nogc_sync_mut/http_client/github_artifact_endpoint_v1.spl:105`,
  `src/lib/nogc_sync_mut/sosix/contain_canary_probe_linux.spl:44`,
  `src/lib/nogc_sync_mut/http_server/types.spl:470`,
  `src/lib/nogc_sync_mut/spipe/domain_readers.spl:345`,
  `src/lib/nogc_sync_mut/io/darwin_seatbelt_contain_owner_v1.spl:272`,
  `src/lib/common/processing/db_existence_join_u32_word_abi.spl:121`
- docstring before `-x`: `src/{lib/nogc_sync_mut,lib/gc_async_mut,lib/nogc_async_mut}/runtime_value.spl:520`,
  `src/os/kernel/net/tls_shim.spl:496,504,517,556,564,572`,
  `src/os/kernel/net/driver_shim.spl:179`

A lint (same-indent unary line after an expression or inline-if line) would
close the class. Not added here.
