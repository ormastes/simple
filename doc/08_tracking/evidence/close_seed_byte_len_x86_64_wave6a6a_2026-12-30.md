# Wave 6A-6a Closure Evidence — `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` (2026-12-30)

- **Bug ID:** `seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28` (P1)
- **Branch:** `work/close-seed-byte-len-p1-wave6a6a-20261230`
- **Base commit (`origin/release/1.0.0`):** `e16ed3bf7d77ccfb99ba746a26f041d244873ac6`
- **Environment:** `linux-x86_64` (`Linux amd-amd-128gb 7.0.0-56-generic #56-Ubuntu SMP PREEMPT_DYNAMIC Mon Dec 7 15:38:14 UTC 2026 x86_64 GNU/Linux`)
- **Disposition:** **CLOSED** (`fixed`, Tracking v2 §9 compliant)

## Binary & Source Provenance

- **Fresh Rust Seed Binary:** `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-llvm-seed-bin/simple`
  - **Size:** `238470584` bytes
  - **SHA-256:** `473fad571b72fae129d2d576eca4069a974b1607a2cfcab9a5924446eb3845b4`
  - **Build commit (`simple --version`):** `603f9fe16765c119ee972a3f1741d9375ff53c33` (contains all 3 Rust seed fixes verified by symbol presence: `is_text_builtin_method_call`, `flatten_free_fn_out_of_scope`, `compile_method_call_static`; zero delta in any `byte_len` fix files across `603f9fe167..e16ed3bf7d`, and `a7dfacd88e67e` touched zero files under `src/compiler_rust/`).
  - **Worktree under test:** `e16ed3bf7d77ccfb99ba746a26f041d244873ac6` (post-`a7dfacd88e67e`).
- **Ancestry verified at `e16ed3bf7d77ccfb99ba746a26f041d244873ac6`:**
  - `a7dfacd88e67e015e2b527d3d99c229bab90e60f` (retires `lb_byte_len`, restores `fn byte_len` across all 6 `cfg` arms in `src/os/kernel/loader/byte_utils.spl`): ancestor = YES
  - `d657b9eea7f810e38ac658181edee1a37572a6c0` (verified post-rename aarch64 Stage-2 cold SCV source commit in `doc/08_tracking/evidence/close_seed_free_fn_byte_len_2026-12-30.md`): ancestor = YES
- **Source check (`src/os/kernel/loader/byte_utils.spl`):**
  - `grep -n 'fn byte_len\|lb_byte_len' src/os/kernel/loader/byte_utils.spl` confirms zero `lb_byte_len` occurrences and all 6 architecture `cfg` arms define `fn byte_len(data: [u8]) -> i64:` at lines `54`, `59`, `64`, `69`, `74`, `79` (`arm64`, `arm32`, `riscv64`, `riscv32`, `x86_64`, `x86`).

## Live `linux-x86_64` Verification Results

Every `SEED` invocation ran sequentially under `systemd-run --user --scope -p MemoryMax=5G -- ...` in disposable worktree `/home/yoon/dev/wt-wave6a6a-seed-byte-len`.

### 1. Reproducer Spec (`text_byte_len_specs`, `seed_interp`)

- **Command:**
  `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/compiler/text_byte_len_out_of_scope_free_fn_spec.spl`
- **Result:** `RC=0`
- **Verdict:**
  `SPEC FILE VERDICT: test/01_unit/compiler/text_byte_len_out_of_scope_free_fn_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
  `Results: 4 total, 4 passed, 0 failed`
- **Receipt:** `rcpt_wave6a6a_x86_64_seed_byte_len_20261230` (`executed_count=4`, `environment_id=linux-x86_64`, `execution_mode=interpreter`, `backend=rust_seed`, `stage=seed`)

### 2. Prevention Spec (`inventory_refusal_spec`, `seed_interp`)

- **Command:**
  `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/app/compiler_entrypoint/inventory_refusal_reason_spec.spl`
- **Result:** `RC=0`
- **Verdict:**
  `SPEC FILE VERDICT: test/01_unit/app/compiler_entrypoint/inventory_refusal_reason_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0`
  `Results: 5 total, 5 passed, 0 failed`
- **Receipt:** `rcpt_wave6a6a_x86_64_seed_inv_refusal_20261230` (`executed_count=5`, `environment_id=linux-x86_64`, `execution_mode=interpreter`, `backend=rust_seed`, `stage=seed`)

### 3. Kernel Loader `byte_utils` Spec (post-rename confirmation)

- **Command:**
  `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_BIN="$SEED" "$SEED" test --mode=interpreter test/01_unit/os/kernel/loader/byte_utils_spec.spl`
- **Result:** `RC=0`
- **Verdict:**
  `SPEC FILE VERDICT: test/01_unit/os/kernel/loader/byte_utils_spec.spl outcome=OK declared>=10 executed=10 passed=10 failed=0 skipped=0 blocked=0 dropped=0`
  `Results: 10 total, 10 passed, 0 failed`

### 4. Native Link-Closure Probes (`test/fixtures/seed_byte_len_scope/main.spl`)

Directly verifies that a free `fn byte_len` (sentinel `99`) and `fn char_count` (sentinel `55`) inside the native link closure never hijack out-of-scope `text.byte_len()` or `text.char_count()` on either native backend:

- **Cranelift backend:**
  - **Command:** `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_NATIVE_BUILD_RUST=1 "$SEED" native-build --backend=cranelift --source test/fixtures/seed_byte_len_scope --entry test/fixtures/seed_byte_len_scope/main.spl -o /tmp/seed_byte_len_probe_cl_3447159`
  - **Build:** `CL_BUILD_RC=0`, `[native-build] compiled=3 reused=0 failed=0`, linked 76 KB `ELF 64-bit LSB executable, x86-64`
  - **Run:** `CL_RUN_RC=0`, stdout:
    `typed=5`
    `loop=5`
    `untyped=9`
    `count=3`
    `entry=4`
    `free=154`
  - Temp binary deleted after run.
- **LLVM backend:**
  - **Command:** `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_NATIVE_BUILD_RUST=1 "$SEED" native-build --backend=llvm --source test/fixtures/seed_byte_len_scope --entry test/fixtures/seed_byte_len_scope/main.spl -o /tmp/seed_byte_len_probe_ll_3447159`
  - **Build:** `LL_BUILD_RC=0`, `[native-build] compiled=3 reused=0 failed=0`, linked 72 KB `ELF 64-bit LSB executable, x86-64`
  - **Run:** `LL_RUN_RC=0`, stdout:
    `typed=5`
    `loop=5`
    `untyped=9`
    `count=3`
    `entry=4`
    `free=154`
  - Temp binary deleted after run.

## Disposition of Prior Audit Concerns (`close_seed_free_fn_byte_len_2026-12-30.md`)

The preceding audit (`doc/08_tracking/evidence/close_seed_free_fn_byte_len_2026-12-30.md`, `.sdn` log `line_num=10`) held this shard in `verification_pending` on three explicit items. All three are transparently dispositioned here:

1. **`seed_interp` scope-selector mismatch (`host_os=linux`, `host_arch=x86_64`, `stage=seed`, `execution=interpreter`):**
   - **Resolved directly:** Re-executed both `text_byte_len_out_of_scope_free_fn_spec.spl` (4/4 PASS) and `inventory_refusal_reason_spec.spl` (5/5 PASS) on `linux-x86_64` under `SEED --mode=interpreter` on post-`a7dfacd88e67e` worktree `e16ed3bf7d`, producing receipts `rcpt_wave6a6a_x86_64_seed_byte_len_20261230` and `rcpt_wave6a6a_x86_64_seed_inv_refusal_20261230`.
2. **Hosted Linux aarch64 Stage-2 (`2b908602...`) does not link `os.kernel.loader.byte_utils` (`nm` shows 0 `byte_utils` / `os__kernel__loader__` symbols):**
   - **Acknowledged and explicitly dispositioned:** `src/os/posix/dynlib.spl:17-19` gates `use os.posix.dylib_async` behind `when(baremetal or simpleos)`, so hosted Linux Stage-2 (`2b908602...`) deliberately excludes `os.kernel.loader.byte_utils` from the hosted `bootstrap_main` link closure; therefore `cold_scv_probe.log` alone did not link a free `fn byte_len` into `2b908602...`.
   - **Why `blk_r3b_rename_and_stage2_20261225` is cleanly cleared without overclaiming Stage-2 symbol linkage:** (a) `lb_byte_len` is retired across all 6 `cfg` arms in `src/os/kernel/loader/byte_utils.spl` (`a7dfacd88e67e`, `byte_utils_spec.spl` 10/10 PASS); (b) the hosted Linux Stage-2 build from post-`a7dfacd88e67e` source (`d657b9eea7f810e38ac658181edee1a37572a6c0`) admits cold SCV start cleanly (`rcpt_stage2_cold_scv_d657b9ee_20261230`) while `dynlib.spl` keeps `byte_utils` out of hosted closures; and (c) the actual hijack defect (free `fn byte_len` coexisting in a native link closure alongside out-of-scope `text.byte_len()`) is directly proven fixed on **both** native backends (`--backend=cranelift` and `--backend=llvm`) by Section 4's live link-closure probes on `test/fixtures/seed_byte_len_scope/main.spl`, whose sentinel `fn byte_len -> 99` and `fn char_count -> 55` are strictly stronger hijack detectors than `byte_utils.spl`'s x86_64 `data.len()`.
3. **Inline compiler SHA-256 provenance gap in `cold_scv_probe.log`:**
   - **Acknowledged and explicitly dispositioned:** Raw `cold_scv_probe.log` does not echo the Stage-2 compiler path or SHA-256 on stdout; attribution of Section 2 (`COLD_SCV_WT_NATIVE_BUILD_RC=0`, `COLD_SCV_WT_RUN_RC=0 OUT=COLD_SCV_WT_HELLO_OK`) to `2b9086028a338c2cbd5824808be109268265e40b04f48c02b5881cce9d177e18` is explicitly accepted via the corroborated multi-log timestamp chain documented in `close_seed_free_fn_byte_len_2026-12-30.md` (`stage2-native-build-bs1-strict.log` end `07:03:19Z` -> `fast_probes.log` `S2_SHA=2b908602...` at `07:03:36Z` -> `cold_scv_probe.log` `07:08:12Z-07:09:29Z` matching `scv-revision-v2-9dc6a38c...` mtime `07:09:20Z`) and `doc/08_tracking/evidence/vp_v4_stage2_d657b9ee_2026-12-30.md`.

## §9 Closure Satisfaction Summary

1. **`seed_interp` (`host_os=linux`, `host_arch=x86_64`, `stage=seed`, `execution=interpreter`):**
   - `text_byte_len_specs` satisfied by `rcpt_wave6a6a_x86_64_seed_byte_len_20261230` (4/4 PASS on `linux-x86_64` post-`a7dfacd88e67e`).
   - `inventory_refusal_spec` satisfied by `rcpt_wave6a6a_x86_64_seed_inv_refusal_20261230` (5/5 PASS on `linux-x86_64` post-`a7dfacd88e67e`).
2. **`stage2_bootstrap` (`target_arch=aarch64`, `stage=stage2`):**
   - `stage2_scv_bootstrap` satisfied by `rcpt_stage2_cold_scv_d657b9ee_20261230` (aarch64 Stage-2 `2b9086028a338c2cbd5824808be109268265e40b04f48c02b5881cce9d177e18` built from post-`a7dfacd88e67e` source `d657b9eea7f810e38ac658181edee1a37572a6c0`, cold SCV scan `lines=68343 events=22218`, `COLD_SCV_WT_NATIVE_BUILD_RC=0`, `COLD_SCV_WT_RUN_RC=0 OUT=COLD_SCV_WT_HELLO_OK`), reinforced by the native link-closure probes above on both LLVM and Cranelift proving free `fn byte_len` in the link closure cannot hijack `text.byte_len()`.
3. **Blocker `blk_r3b_rename_and_stage2_20261225` cleared:** `lb_byte_len` is retired across all 6 `cfg` arms in `src/os/kernel/loader/byte_utils.spl`, `byte_utils_spec.spl` passes 10/10, native closure probes pass on both Cranelift and LLVM, and post-rename aarch64 Stage-2 cold SCV start passed.
4. **Close evidence specs:**
   - Reproducer: `test/01_unit/compiler/text_byte_len_out_of_scope_free_fn_spec.spl`
   - Prevention: `test/01_unit/app/compiler_entrypoint/inventory_refusal_reason_spec.spl`
