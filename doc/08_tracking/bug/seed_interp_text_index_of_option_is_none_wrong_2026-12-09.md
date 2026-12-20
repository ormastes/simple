# Seed interpreter: `text.index_of` / `Option.is_none()` give wrong results on some lines

**Status:** open (reported by broker item D lane, PR #15548; not yet reduced to a minimal repro).
**Engine:** Rust seed interpreter.
**Found by:** `src/app/debug_broker/registry.spl` `record_parse` — parsing `key: value`
lines with `line.index_of(": ")` and `.is_none()` misclassified some lines.

## Workaround in tree
`record_parse` uses `contains(": ")` + `split(": ")` (re-joining the tail so values that
contain `": "` survive), marked `DELIBERATE SHORTCUT`. Revert to `index_of` once fixed.

## Next
Reduce to a minimal spec under the seed; compare with the pure-Simple interpreter (oracle).
