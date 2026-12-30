# Wave 3 Lane 26 Evidence — `rt_process_run_with_limits_no_c_owner_2026-10-25`

- **Date:** 2026-12-23
- **Bug:** `rt_process_run_with_limits_no_c_owner_2026-10-25` (P2, `common` / `runtime.abi_sffi` / `reviewed`)
- **Base `origin/release/1.0.0` SHA:** `a04cea420e99338ab9d762a9996f8b495a331188`
- **Host:** Linux `aarch64`
- **Closure Policy:** `allowed_common_global` (reviewed `common` bug closed on one eligible passing lane with real core-C runtime execution evidence)

## Core-C Bootstrap Runtime Capsule Build & Self-Check

- **Command:** `sh scripts/check/build-core-c-bootstrap-runtime-capsule.shs --output <scratch>`
- **Result:** `core_c_runtime_capsule_status=pass`, `core_c_runtime_capsule_selfcheck=pass`, `core_c_runtime_capsule_checks_executed=80`
- **Archive SHA-256 (`libsimple_runtime.a`):** `7a0f073ea322214fadb0bfd672a8d92d734ddf3166a56469609f2f9c042465ec`
- **Manifest SHA-256 (`capsule.manifest`):** `06ead3a437bcc765ae65bee0907154f842e23ef45e884b9726869748c88c5493`
- **Exported symbols confirmed via `nm` on `libsimple_runtime.a`:**
  - `T rt_process_run_with_limits` (from `src/runtime/runtime_process.c:3151`)
  - `T rt_process_run_with_limits_tuple` (from `src/runtime/runtime_native.c:24000`)

## Real Core-C Execution Verification (`src/runtime/test/process_run_with_limits_selfcheck.c`)

Compiled with `clang -std=gnu11 -Wall -Wextra -Werror -O1 -Isrc/runtime` and linked against the freshly built core-C capsule `libsimple_runtime.a` (`-lpthread -lm -ldl`):

- `PASS 1/5 echo_array`: `rt_process_run_with_limits("/bin/sh", 7, ["-c", "echo hi"], 10000, 0, 0, 0, 0)` returned stdout `"hi\n"`, stderr `""`, exit `0`.
- `PASS 2/5 rlimit_nofile_64_array`: `max_fds=64` enforced `RLIMIT_NOFILE`; `ulimit -n` returned `"64\n"`, exit `0`.
- `PASS 3/5 timeout_array`: `timeout_ms=150` killed `sleep 5`, reported `"timeout reached"` in stderr, exit `-1`.
- `PASS 4/5 invalid_command_array`: empty command rejected with `"invalid command"` in stderr, exit `-1`.
- `PASS 5/5 rlimit_nofile_64_tuple`: `rt_process_run_with_limits_tuple` returned a valid raw 3-word block `[stdout, stderr, untagged_status]` with stdout `"64\n"`, stderr `""`, status `0`.
- **Verdict:** `CORE_C_PROCESS_RUN_WITH_LIMITS: ALL PASS (5/5)`.

## Simple Specs Executed

1. `test/01_unit/compiler/backend/native_runtime_tuple_result_abi_spec.spl --mode=interpreter` (tip seed `sha256:8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`): **7/7 PASS** (`22629ms`) — verifies both pure-Simple Cranelift and LLVM backends route `rt_process_run_with_limits` (8 post-split words) to `rt_process_run_with_limits_tuple`.
2. `test/01_unit/runtime/process_run_with_limits_c_owner_spec.spl --mode=interpreter` (with `SIMPLE_CORE_C_RUNTIME_ARCHIVE` pointing to the built capsule `libsimple_runtime.a`): **3/3 PASS** — checks C declarations/definitions, backend routing & Rust twin symbol tables, `-Wall -Wextra -Werror` syntax check, and links + runs all 5 cases of `process_run_with_limits_selfcheck.c`.
3. `test/01_unit/runtime/process_run_with_limits_c_owner_spec.spl --mode=interpreter` (without `SIMPLE_CORE_C_RUNTIME_ARCHIVE`): **3/3 PASS**.

## Close Evidence Mapping

- `reproducer=test/01_unit/compiler/backend/native_runtime_tuple_result_abi_spec.spl`
- `prevention=test/01_unit/runtime/process_run_with_limits_c_owner_spec.spl`

## Note on Unexecuted Full-Tree Census Spec

- `test/01_unit/compiler/backend/runtime_tuple_result_facade_census_spec.spl` performs a full `dir_walk("src")` and `file_read` pass in the seed interpreter (timed out at 55s–90s in earlier runs) and is not claimed as passed by this close record.
