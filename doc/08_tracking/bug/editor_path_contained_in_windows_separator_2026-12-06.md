# `path_contained_in` refuses every containment on Windows (native absolute vs "/" prefix)

- **Filed:** 2026-12-06 (found during the io_runtime dir_walk unification, PR for
  `work/ioruntime-dirwalk-unify-20261206`)
- **Status:** OPEN — recorded, not fixed (out of scope for the dir_walk PR; the
  check is sandbox-policy security surface and belongs to the editor-extensions owner)
- **Host:** Windows 11, seed `simple-local-20261205-lazyjit-beta.exe` (interpreter).
  POSIX unaffected (absolute paths already use `/`).

## Symptom

`std.lib.editor.extensions.runtime.path_contained_in(child, root)`
(`src/lib/editor/extensions/runtime.spl:100`) returns **false** for a child that
is genuinely inside root whenever `rt_path_absolute` succeeds on Windows:
`path_canonicalize` resolves both sides to NATIVE absolute paths
(`C:\...\extensions\markdown-notes`), but the containment prefix is built as
`canon_root + "/"` (`...\extensions/`), so `canon_child.starts_with(prefix)`
never matches a backslash-joined child.

First observable victim: `ExtensionHost._runtime_path_allowed`
(`src/lib/editor/extensions/host.spl:595`), which makes every sandboxed
extension dispatch answer `blocked-runtime / extension root not allowed` on
Windows even when the extension root is in `allowed_roots`.

## Evidence (A/B on the same host, same spec)

`test/01_unit/lib/editor/extension_discovery_contract_spec.spl`:

- Baseline (raw `io_runtime.dir_walk`, pre-unification): 3 `it` blocks fail —
  discovery itself finds 0 manifests because raw backslash walked paths break
  `_extension_host_is_manifest_path`'s `split("/")`, so the sandbox check is
  never even reached.
- After the dir_walk unification (canonical `/` walk): discovery blocks pass;
  the sandbox `it` now REACHES `_runtime_path_allowed` and fails there with
  `extension root not allowed` — exposing this latent bug.

The unification did not introduce the defect: the canonical/lexical inputs to
`path_contained_in` are identical strings on POSIX, where the spec passes.

## Suggested fix (owner to decide)

Normalize both canonicalized sides to `/` before the prefix test — the same
shape as `_dir_compare_key` in `src/lib/nogc_sync_mut/file_system/dir_ops.spl`
(drop `\\?\` verbatim prefix, `replace("\\", "/")`, case-fold on
case-insensitive hosts). Touches sandbox containment semantics, so it needs the
editor-extensions owner's review, not a drive-by.
