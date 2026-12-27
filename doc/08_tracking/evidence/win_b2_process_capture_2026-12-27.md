# Windows Lane B2 — `nativeall_process_capture_tuple_provider_missing_2026_11_06` Evidence (2026-12-27)

## Summary

All Windows native-all link/run, P2 compiled SSpec, Cargo runtime owner, and prevention SSpec requirements for `nativeall_process_capture_tuple_provider_missing_2026_11_06` passed on `windows_x86_64` (`DESKTOP-VMF96U6`).

- **Tested source SHA:** `e80f9d00b97d4268f4c0b7b234ab0438d0afa170`
- **Stage-2 MSVC compiler:** `stage2-admitted/simple.exe` (`70,815,232 B`, `sha256: 54e02ebe664a968b99a186831863d879b38fc7b324897c793ed52c45e7fbd088`, from pinned `56e6b9de0c24`)
- **Rust seed (prevention spec only):** `stage2-runtime-authority/simple.exe` (`23,152,128 B`, `sha256: d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`)
- **Runtime authority (pre-ceded Windows native-all):** `C:/dev/wt-win-b2/build/native_cache/runtime_owner_c/4aa32e209bb926bdeb7d3707` (`simple_native_all.lib` `124,243,516 B` + sealed `LLVM-C.lib` `299,868 B`)
- **Build mode:** strict `src -> obj` (`file -> obj`), `--backend llvm --target x86_64-pc-windows-msvc --threads 1`, `SIMPLE_FILE_WORKERS=1`

## Results

### Step 1 — Windows `native-all` Link & Run (`process_capture_owned_block/main.spl`)

```powershell
$env:SIMPLE_FILE_WORKERS = "1"
$env:SIMPLE_RUNTIME_PATH = "C:/dev/wt-win-b2/build/native_cache/runtime_owner_c/4aa32e209bb926bdeb7d3707"
$env:SIMPLE_CC = "C:/dev/tool/clang+llvm-23.1.1-x86_64-pc-windows-msvc/bin/clang.exe"
$env:SIMPLE_NATIVE_BUILD_CACHE_DIR = "C:/dev/wt-win-b2/build/native_cache"
& $stage2 native-build --target x86_64-pc-windows-msvc --backend llvm --threads 1 `
  --runtime-path C:/dev/wt-win-b2/build/native_cache/runtime_owner_c/4aa32e209bb926bdeb7d3707 `
  --entry test/fixtures/compiler/process_capture_owned_block/main.spl `
  -o build/b2/proc_owned.exe
```

- **Build:** `B2_BUILD_RC=0` (`4m46s`, 83/83 modules compiled, 0 MIR errors, linked against `simple_native_all.lib` + `LLVM-C.lib`).
- **Artifact:** `build/b2/proc_owned.exe` (`6,137,344 B`, `sha256: b05c1e1e5fef3d611436bef5a4b4d99b4c593905ca9f06177fac05cab66b01e1`).
- **Run with `SIMPLE_MEM_HARDEN=1`:** stdout `process capture owned block OK`, `RUN_HARDEN_RC=0`.
- **Run without `SIMPLE_MEM_HARDEN`:** `RUN_PLAIN_RC=10` (matches expected non-hardened contract).

### Step 2 — Compiled Native SSpec (`process_capture_owned_result_spec.spl`)

```powershell
$env:SIMPLE_TIMEOUT_SECONDS = "2400"
& $stage2 native-build --target x86_64-pc-windows-msvc --backend llvm --threads 1 `
  --runtime-path C:/dev/wt-win-b2/build/native_cache/runtime_owner_c/4aa32e209bb926bdeb7d3707 `
  --entry test/01_unit/lib/nogc_sync_mut/process_capture_owned_result_spec.spl `
  -o build/b2/proc_owned_spec.exe
& .\build\b2\proc_owned_spec.exe
```

- **Build:** `SPEC1_BUILD_RC=0` (`12m11s`).
- **Artifact:** `build/b2/proc_owned_spec.exe` (`6,758,400 B`, `sha256: 5c50cd46d859457ba96b8b22b6bbb99fd48c43d138f90f891c32f177d2ef253d`).
- **Run:** `SPEC1_RUN_RC=0` — **5/5 PASS**:
  - `it rejects a null block without reading it ... ok`
  - `it accepts nil output streams and preserves a signed raw status ... ok`
  - `it rejects an invalid text handle in either stream ... ok`
  - `it copies both real process streams before releasing the block ... ok`
  - `it preserves a real child's empty output ... ok`

### Step 3 — Rust Runtime Owner Unit Tests

```powershell
cargo test --manifest-path src/compiler_rust/Cargo.toml --target-dir build/b2-cargo -j 2 -p simple-runtime --lib unbounded_tuple_facade_
```

- **Result:** `2/2 PASS` (`0.18s`, `B2_CARGO_RC=0`).

### Step 4 — Distinct Prevention Spec (`process_capture_evidence_v1_spec.spl`)

```powershell
$env:SIMPLE_LIB = "src"
& $seed test test/01_unit/lib/io/process_capture_evidence_v1_spec.spl --mode=interpreter --no-session-daemon
```

- **Result:** `PREV_EV1_RC=0`, `6 examples, 0 failures` (`1093ms`).
- `SPEC FILE VERDICT: test/01_unit/lib/io/process_capture_evidence_v1_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0`

## Follow-up Note

`src/compiler/70.backend/backend/llvm_native_link_orchestrator.spl:132-135` defaults `owner_root` to relative `"build/native_cache"` when `SIMPLE_NATIVE_BUILD_CACHE_DIR` is empty inside the link worker, which trips `native_all_support.spl:20`'s absolute-path check. Step 1 and Step 2 bypassed this cleanly without modifying compiler code by passing the pre-ceded absolute archive directory via `--runtime-path`.
