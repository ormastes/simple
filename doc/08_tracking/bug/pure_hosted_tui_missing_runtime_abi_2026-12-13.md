# Pure hosted TUI links require missing runtime functions

**Status:** VERIFICATION_PENDING (P2; 2026-12-24, vpclean-l2). The missing functions are in the full pure archive; the smoke stopped before its TUI steps on another fault, native_build_clean_fails_when_cache_scope_absent_2026-12-24; see blk_vpl2_pure_tui_full_smoke.

The canonical standalone and app TUI entry closures both compiled to native objects with the retained pure Stage 2 producer at `5fc67046a9b4`. The release hosted LLVM linker selected the pure archive by SHA-256 and then reported missing runtime functions.

- Standalone TUI requires `rt_mutex_new` from the synchronous `mutex_new_gate` path. The pure stdout writer in #16819 resolves `rt_println`.
- The app TUI requires `rt_mutex_new`, `rt_stdin_read_line` and `rt_strlen`.

The 28-member diagnostic pure archive used for both links, including the pure text and stdout providers, has SHA-256 `a531fc753412a5c561722c964e4a242bea9375e846c6fcb4cca60a46afd99322`. The compiler selected 128 modules for standalone and 207 for the app. The link path used the archive selection from #16777. It never produced an executable for either smoke.

Reproduce with the entry closures in `scripts/check/check-simple-core-runtime-smoke.shs`, hosted LLVM, and an explicit `SIMPLE_SIMPLE_CORE_PATH` to the pure archive. The retained archive was assembled with duplicate-declaration corrections for some modules because its producer predates the relevant LLVM fixes. A fresh integrated pure compiler and full archive build are separately required.

The mutex needs a real hosted ABI owner compatible with `src/lib/nogc_sync_mut/concurrent/mutex.spl`, including tagged handle validation, acquire/release semantics, and the protected value on unlock. The current pure atomic fallback documents single-thread reads and writes. The new raw input and length providers need compatible pointer, EOF, and buffer-lifetime semantics.

## 2026-12-18 Verification Check (`lane-7-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`.
- **Reason kept `verification_pending`:** Requires a fresh Stage-4 `native-build --emit-archive` build and `scripts/check/check-simple-core-runtime-smoke.shs` (`TUI_BIN`/`TUI_APP_BIN` hosted link); `rc.71` cannot build the pure archive from tip source.
