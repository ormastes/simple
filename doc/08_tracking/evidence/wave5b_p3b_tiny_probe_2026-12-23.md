# Wave 5B-2 Evidence — Windows Stage 3b Tiny-Probe Compile Verification (2026-12-23)

- **Bug:** `native_build_tiny_probe_compile_hang_900s_2026-12-13` (`P3`, `platform_specific`, `host_os=windows`, `stage=stage3`, `backend=llvm`)
- **TODO:** `#1356`
- **Source SHA:** `c253f3ddee2dc6a45bf3a38b7f9787d47d860754`
- **Stage 3b Compiler:** `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost-p3b/phase3-b/simple.exe`
  - **Size:** `124,391,424` bytes (`Simple v1.0.0-rc.1`)
  - **SHA-256:** `d406c75bce3496a035512b50f46c30fcdd28034b81e3389085008edfe7b5a9ac`
- **Toolchain / Environment:** `windows_x86_64`, `SIMPLE_WINDOWS_ABI=msvc`, `SIMPLE_LINKER_FLAVOR=msvc`, `LLVM_SYS_231_PREFIX=C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc`, `--runtime-bundle core-c-bootstrap`, `--mode one-binary`, `--threads 1`
- **Observer / Trace Flags:** `scripts/bootstrap/coordinator-exit-observer.shs` (`run_with_mem_guard P3b`) + Python Win32 DWORD hook (`SIMPLE_WINDOWS_EXIT_OBSERVER_HOOK`), `SIMPLE_PHASE_RSS=1`, `SIMPLE_COMPILER_TRACE=1`, `SIMPLE_BUILD_TRACE=1`

## Results (4/4 PASS, All Well Under 900 s Deadline)

| Run | Source | Cache | Wall | `shell_exit_status` | `native_exit_status` | `output_exists` | `silent_pre_link_death` | `[codegen]` RSS | `post_codegen_collect` | `phase=link` | Run RC / Stdout |
|-----|--------|-------|------|---------------------|----------------------|-----------------|-------------------------|-----------------|------------------------|--------------|-----------------|
| `cold1` | `test/04_smoke/windows_native_hello.spl` | fresh (`cache_cold1`) | `52s` | `0` | `"0x00000000"` | `true` | `false` | `585 MiB` (`elapsed_s=0`) | `0ms` (`599752 -> 599796 KiB`) | `8466ms` (total `10502ms`) | `0` / `windows native hello` |
| `cold2` | `test/04_smoke/windows_native_hello.spl` | fresh (`cache_cold2`) | `51s` | `0` | `"0x00000000"` | `true` | `false` | `585 MiB` (`elapsed_s=0`) | `1ms` (`599820 -> 599864 KiB`) | `8421ms` (total `10451ms`) | `0` / `windows native hello` |
| `warm3` | `test/04_smoke/windows_native_hello.spl` | warm (`cache_cold2`) | `52s` | `0` | `"0x00000000"` | `true` | `false` | cached (`cached=1`) | cached | `8516ms` (total `10472ms`) | `0` / `windows native hello` |
| `probe7_cold` | `build/w5b_probe7/g02_div_zero_7line.spl` (7-line guarded div-zero probe, removed after run) | fresh (`cache_probe7_inrepo`) | `264s` (incl. SCV snapshot for new untracked file; compile+link `10.7s`) | `0` | `"0x00000000"` | `true` | `false` | `757 MiB` (`elapsed_s=0`) | `0ms` (`775620 -> 775664 KiB`) | `8450ms` (total `10741ms`) | `0` / `div_zero_probe=0 ok=7` |

## Command Shape

```sh
run_with_mem_guard P3b "$LOG" \
  "$P3B" native-build \
  --target x86_64-pc-windows-msvc \
  --backend llvm \
  --runtime-bundle core-c-bootstrap \
  --mode one-binary \
  --threads 1 \
  --cache-dir "$CACHE_DIR" \
  --runtime-path "$SIMPLE_RUNTIME_PATH" \
  "$SRC" \
  -o "$OUT_EXE"
```

## Notes

- Zero post-codegen hangs observed across 3 fresh-cache and 1 warm-cache Stage 3b native builds (`post_codegen_collect` finished in `0-1ms` on every uncached run; link finished in `8.4-8.5s`).
- Temporary directories `%TEMP%\w5b-tiny-probe` and `C:\dev\wt-goal-w2-bootstrap\build\w5b_probe7` were removed after verification.
- The earlier intermittent `1/2` report (`c508efec...`, `reproducible_by=NONE`) did not reproduce on the current Windows Stage 3b compiler (`d406c75b...`).
- Note on `probe7_cold`: initial attempt outside the checkout failed admission (`SCV-E-ADMISSION: native entry must be inside the checkout`), so the 7-line probe was placed temporarily at `build/w5b_probe7/g02_div_zero_7line.spl` and deleted immediately after execution.
- Also note: the final wrapper invocation for `probe7_cold` returned exit code `1` after printing `RUN_RC=0 STDOUT=div_zero_probe=0 ok=7` due to a shell cleanup quirk in the inline script; both `.status.sdn` (`shell_exit_status: 0`, `native_exit_status: "0x00000000"`) and the compiled binary execution (`RUN_RC=0`) succeeded cleanly.
