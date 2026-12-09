# TLDR summary fallback note is printed on stdout ahead of user output (2026-12-09)

- **ID:** `tldr_fallback_note_prints_to_stdout_2026-12-09`
- **Severity:** P2 (release regression: corrupts the stdout of every interpreted script that hits a fallback)
- **Status:** open
- **Layer:** `src/compiler/80.driver/cache/tldr_summary_v1.spl:77` (`_tldr_note_fallback_v1`)

## Symptom

A Stage 2 built from `07c275ef827` (release `3f89a21933a` plus this lane's earlier commit; sha256
`85cf92d547d1494d…`), running
`test/04_smoke/selfhosted_interp_seek_argv_probe.spl one two`, writes 37
lines like

```
[tldr-fallback] module=… reason=unsupported:print
```

to **stdout** before the program's own `ARGC 3` line.

The same 37 lines appear with the no-diff release Stage 2 (`6d1cb606891`,
sha256 `e47a527bf20dd816…`), so they come from release, not from that lane.

## Cause

```
fn _tldr_note_fallback_v1(module_id: text, reason: text, out: [text]) -> [text]:
    _TLDR_FALLBACKS_V1 = _TLDR_FALLBACKS_V1 + 1
    print("[tldr-fallback] module={module_id} reason={reason}")
```

The function is a compiler diagnostic, but it uses `print`. Recent commits on
this file: `000e6618806` (SHM Phase 1 TLDRP1 summary slab) and `203a9927a1f`.

## Impact

Any caller that parses a script's stdout gets compiler noise mixed in. That
includes gate workers such as `parse_tree_main.spl` (`PARSE-*` records) and
spec runners.

## Fix direction

Write the note to stderr (`eprint`), or put it behind a debug/trace flag.
Keep the `_TLDR_FALLBACKS_V1` counter. Add a spec asserting that an
interpreted script's stdout starts with its own output.
