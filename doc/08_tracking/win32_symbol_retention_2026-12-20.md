# Win32 Symbol Retention Decision Analysis — TODO #1220 (2026-12-20, lane wt-b)

- **Row:** `todo:1220` (P3, windows) — "[host: windows] Resolve whether the
  ordinary Windows GNU release Stage 2 CLI must retain all 11 Win32 functions."
- **Linked bug:** `doc/08_tracking/bug/posix_gated_runtime_symbols_invisible_on_windows_2026-08-31.md`
  — **CLOSED `fixed` 2026-12-18** (`2eb09ba36368`); the 11-function exposure
  question was explicitly carved out to TODO #1220 as an owner decision
  (`blk_todo1220_owner_decision_11_win32`, still open as of 2026-12-19,
  `doc/08_tracking/evidence/goal_win_w4b_gitlink_sym_sdl_2026-12-19.md`).
- **Scope:** decision-ready analysis only. **No symbols were deleted or
  modified.** All commands below are read-only greps over
  `origin/release/1.0.0` (`3c5c99f75dc`; evidence re-verified identical at
  this base — the referenced sources show no diff from the original
  analysis base `5921248bb75`).

## 1. The 11 functions and their three definition providers

Every one of the 11 is defined in all three providers (none is dead at the
definition level):

| provider | location | notes |
|---|---|---|
| C runtime | `src/runtime/hosted_win32.c` | two sites per name: sentinel stub (`-1`/`false`/`0`, non-Windows builds) + real `CreateWindowExW`/`CreateDIBSection`/`BitBlt` branch under `_WIN32` |
| Rust hosted SFFI | `src/runtime/hosted/win32.rs:848+` | "SFFI exports (signatures match `hosted_backend_win32.spl` verbatim)"; stub mode default, real mode `--features win32-real` |
| Seed interpreter | `src/compiler_rust/compiler/src/interpreter_extern/win32_hosted.rs` + `mod.rs:1617-1624` | `insert_simple!` registrations for all 11 |

`rt_win32_window_new` additionally appears in the compiler ABI-name table
(`src/compiler/50.mir/text_extern_abi.spl:222`,
`src/compiler_rust/compiler/src/codegen/instr/calls.rs:4241`) — a signature
hint, not a call. `src/compiler_rust/compiler/src/pipeline/native_project/tests.rs:3054-3055,4339-4385`
references several names in link-probe symbol lists (test-only usage).

## 2. Per-function caller inventory (live `.spl` code paths)

Referencing files per the linked bug doc §4:
`src/os/compositor/hosted_backend_win32.spl` (compositor backend chain:
`hosted_backend.spl:337,360` selects it for `HOSTED_SURFACE_WIN32`;
`host_services/win32_display_adapter.spl:11,55,63`; `nogc_async_mut/wm/host.spl:49`)
and `src/os/hosted/hosted_win32_mdi_probe.spl` (hosted WM MDI probe app, own
`main` entry).

| # | function | live `.spl` call sites | also referenced by | verdict |
|---|---|---|---|---|
| 1 | `rt_win32_window_new` | hosted_backend_win32.spl:41 (try_create); hosted_win32_mdi_probe.spl:142 (main) | ABI table, interpreter, link probe | **KEEP** |
| 2 | `rt_win32_window_resize` | hosted_backend_win32.spl:66 (resize) | — | **KEEP** |
| 3 | `rt_win32_window_close` | hosted_backend_win32.spl:47,81; hosted_win32_mdi_probe.spl:149,187 | interpreter, link probe | **KEEP** |
| 4 | `rt_win32_message_pump` | hosted_win32_mdi_probe.spl:184 (pump loop); declared hosted_backend_win32.spl:14 | interpreter | **KEEP** |
| 5 | `rt_win32_dib_create` | hosted_backend_win32.spl:44 (try_create); hosted_win32_mdi_probe.spl:147 (main) | interpreter, link probe | **KEEP** |
| 6 | `rt_win32_dib_resize` | hosted_backend_win32.spl:69 (resize) | — | **KEEP** |
| 7 | `rt_win32_dib_free` | hosted_backend_win32.spl:78 (free); hosted_win32_mdi_probe.spl:186 (main) | interpreter | **KEEP** |
| 8 | `rt_win32_dib_fill_rect` | hosted_backend_win32.spl:94,98 (clear/fill_rect); hosted_win32_mdi_probe.spl:83 (_fill) | interpreter, link probe | **KEEP** |
| 9 | `rt_win32_dib_present` | hosted_backend_win32.spl:125 (present); hosted_win32_mdi_probe.spl:160,175 (main) | interpreter, link probe | **KEEP** |
| 10 | `rt_win32_dib_present_rect` | hosted_backend_win32.spl:129 (present_rect) | link probe | **KEEP** |
| 11 | `rt_win32_dib_read_pixel` | hosted_backend_win32.spl:62 (read_pixel); hosted_win32_mdi_probe.spl:132 (_count_css_pixels) | interpreter | **KEEP** |

Counts: **KEEP 11 / CANDIDATE-DROP 0 / NEEDS-RUNTIME-PROOF 0.**

Every function has at least one live call site on a reachable code path: the
hosted compositor backend chain (selected at runtime by
`rt_hosted_select_surface() == HOSTED_SURFACE_WIN32` on Windows) and/or the
hosted Win32 MDI probe app. No function is test-only (the `tests.rs` link-probe
lists are additional, not sole, references) and none is dead.

## 3. Runtime proof already on record (per-function uniform)

The CLI-exposure question does not split per function — all 11 sit behind the
same link behavior. Three independent measurements already exist in the linked
bug doc and evidence docs:

1. **Retained rc.76 capsule** (2026-12-12 artifact census): `simple.exe`
   SHA-256 `8c7bd290…` exposed **11/11** external text symbols;
   `libsimple_native_all.a` `89ee448a…` defined all 11 (85,422 defined names).
2. **Current-release source-matched link** (bug doc §2026-12-12 addendum,
   `57d54051af48`): the native-all archive defines all 11; the **ordinary
   linked CLI exposed 0/11** — the linker drops the unused optional Win32
   backend via lazy archive extraction + section GC (no forced root references
   the Win32 surface from the CLI entry).
3. **Explicitly rooted probe** (same addendum; probe SHA-256
   `33f32a9bad71…`, archive `7ea393d01e47…`): LLVM-MinGW 23.1.2 linked all 11
   with GC enabled — **linkability for any consumer that needs them is proven**.

`scripts/check/check-windows-gnu-stage2-symbols.shs` already binds this:
exit 3 = "valid evidence with missing executable symbols", recording the
missing names in the receipt so the CLI stays retained for diagnosis.

## 4. Recommendation

1. **Retain all 11 functions in the runtime/archive surface — unanimously
   KEEP.** Live caller evidence exists for each; dropping any would break the
   hosted Windows compositor backend or the MDI probe app at link/extern
   resolution time.
2. **Do not make "11/11 external text symbols in the ordinary Stage 2 CLI"
   the retention gate.** No live caller requires the *CLI itself* to carry
   them: the CLI never enters the compositor chain, the archive provides the
   definitions, and consumer linkability is proven by the rooted probe. The
   digest-bound receipt contract (archive 11/11 + CLI 0/11 recorded as
   evidence, exit 3) already captures exactly this state and keeps the
   requirement recoverable if an owner later rules the CLI must expose them.
3. **If the owner rules the CLI must expose 11/11** (the row's stated exit
   criterion), the fix is link-policy, not source: force-retain the Win32
   surface at the CLI link (e.g. a linker root set like the probe's), then
   collect the digest-bound receipt over the source-matched CLI + archive
   pair. Estimated touch surface: the CI link invocation in
   `.github/workflows/build-binaries.yml` / the runtime-authority verifier —
   no `.spl`/C/Rust source change.
4. Ratchet guards stay as-is: `unbacked_extern_baseline.target-windows.txt`
   (11 `file_list` exclusions) + `check-windows-gnu-stage2-symbols.shs`.

## 5. Evidence commands (all read-only, run at `3c5c99f75dc`)

```sh
# caller inventory per function (live .spl call sites + all providers)
for f in rt_win32_window_new rt_win32_window_resize rt_win32_window_close \
         rt_win32_message_pump rt_win32_dib_create rt_win32_dib_resize \
         rt_win32_dib_free rt_win32_dib_fill_rect rt_win32_dib_present \
         rt_win32_dib_present_rect rt_win32_dib_read_pixel; do
  echo "== $f"; grep -rn --include='*.spl' --include='*.rs' --include='*.c' \
    --include='*.h' "$f" src
done

# backend selection chain (who reaches HostedWin32Backend)
grep -rn 'HostedWin32Backend\|hosted_backend_win32\|hosted_win32_mdi_probe' src
sed -n '325,370p' src/os/compositor/hosted_backend.spl

# definition providers
sed -n '40,70p' src/runtime/hosted_win32.c        # sentinel stubs (non-_WIN32)
sed -n '1,20p'  src/runtime/hosted/win32.rs       # provider module contract
grep -n 'rt_win32' src/compiler_rust/compiler/src/interpreter_extern/mod.rs

# prior runtime measurements (no rebuild needed)
grep -n '11/11\|0/11\|rooted probe' \
  doc/08_tracking/bug/posix_gated_runtime_symbols_invisible_on_windows_2026-08-31.md
```
