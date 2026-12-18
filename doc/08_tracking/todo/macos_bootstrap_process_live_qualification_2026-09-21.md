# macOS bootstrap live process qualification

# TODO: [bootstrap][P1] Run macos_process_live_spec.spl and the Phase2-produced native process-live fixture with absent and present stdbuf after the cold inventory memory blocker is fixed. Source fix and both test forms exist; the first focused compile stopped at 979,808 KiB after 25.4s and produced no artifact. Keep this open until real assertions pass with the admitted Phase2 compiler, recording peak RSS and elapsed time.

Owner: macOS bootstrap verification, coordinated with the Astra memory lane.

See `doc/08_tracking/bug/macos_bootstrap_capsule_scan_and_stdbuf_2026-09-21.md`
for the producer SHA, exact boundary, and test paths. The original eight-defect
platform cluster has separate, passing Stage 2 admission evidence.

2026-09-21 runtime lane: the same fixture now also covers `TMPDIR` containing
shell metacharacters and requires capture/group-file cleanup. The quoting
repair is tracked in `../bug/macos_live_process_tmpdir_shell_quoting_2026-09-21.md`.
The admitted Phase 2 binary SHA256
`9aea8349b6fb411e46b325ecff70d2924173533d4c2e71d41e2619e9998c41a1`
rejects the `test` command; this is not a passing interpreter run. Native
qualification must wait for the SCV inventory memory repair in TODO 319.


## Apple M4 Host Qualification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- **Native Mach-O fixture (`test/fixtures/macos_bootstrap_process_live/main.spl` + `test/01_unit/scripts/macos_process_live_native_test.shs`):**
  - `native-build` (`--target aarch64-apple-darwin --backend llvm --entry-closure --threads 1`): **PASS** (`20,461ms` build, `34.77s` real, peak RSS `988,971,008` bytes)
  - `sh test/01_unit/scripts/macos_process_live_native_test.shs` (tests BOTH absent and present `stdbuf`, quoted `TMPDIR`, and cleanup): **PASS** (`5.53s` real, peak RSS `13,500,416` bytes)
- **Interpreter limitation (`test/02_integration/bootstrap/macos_process_live_spec.spl`):**
  - `simple test --mode=interpreter` fails with `unbound extern function: rt_process_spawn_async_value (no runtime binding) at :1004:8` (`27,939ms`, `28.03s` real, peak RSS `972,587,008` bytes). Native Mach-O lane is **QUALIFIED**; full Stage3 rebuild (`Wave 5`) is not needed for this native fixture, while interpreter binding remains unimplemented in prebuilt `simple`.

## Apple Silicon Host Re-Check (2026-12-18, Wave T2 at `2eb09ba36368`)

- **`test/02_integration/bootstrap/macos_process_live_spec.spl` (`--no-db --mode=interpreter`):** `1 total, 0 passed, 1 failed` (`84703ms`, `137.97s` real, peak RSS `1,332,133,888` bytes); `simple run` diagnostic reports `unbound extern function: rt_file_open (no runtime binding) at :201:8` on deployed Dec-7 `simple` (`cc3b1e9086a4`).
- **`test/02_integration/bootstrap/macos_process_live_tmpdir_expansion_spec.spl` (`--no-db --mode=interpreter`):** `1 total, 0 passed, 1 failed` (`59106ms`, peak RSS `1,196,081,152` bytes).
- **`test/fixtures/macos_bootstrap_process_live/main.spl` (`native-build --backend llvm --entry-closure --threads 1`):** Refused (`exit 3`, `11368 MiB < 12288 MiB SIMPLE_BUILD_MEMORY_RESERVE_BYTES` while sibling build active); requires exclusive headroom for fresh Stage-2 native re-build and rebuilt `simple` with `rt_file_open`.
