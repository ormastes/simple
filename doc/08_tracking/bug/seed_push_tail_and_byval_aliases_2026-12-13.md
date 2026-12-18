# Seed: pushed arrays stay shared with kept copies and by-value callees

**Filed:** 2026-12-13 (lane sub4-s2-alias, Fable review ruling)
**Status: BLOCKED (2026-12-18; blk_seed_array_legacy_pin; prior: ** open (deferred — bootstrap seed only))

## 2026-12-16 Wave 3 (`rel100-closeout4-w3`, `440f06928e84`)

- Deferred under bootstrap-seed-only policy (`src/compiler_rust/compiler/tests/stored_array_values.rs:168` pins legacy non-`mut` write-back; Stage 2 owns value semantics).
- Verified `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_reproducer_spec.spl` (2/2 PASS) and `test/01_unit/compiler/backend/seed_push_tail_and_byval_aliases_prevention_spec.spl` (2/2 PASS) on `rc-1.0.0-rc.71`.
**Area:** Rust seed interpreter (`bin/local/simple`), array value semantics
**Related:** `seed_shares_stored_arrays_value_semantics_2026-12-13` (kept
separate because another lane is editing that record)

Probe `f1_tailif.spl` (copy in `~/.claude/handover/sub4-20261213/`). The seed
keeps sharing one array between a binding and every copy taken from it, so a
later push or index store shows through the copy. The fixed Stage 2
(`work/sub4-s2-alias-20261213`) gives value semantics for these shapes.

| shape | seed | Stage 2 803eb19 (expected) |
|---|---|---|
| `keep(grow_if(true))` where `grow_if` ends in an if whose branches push onto global `g`; then `g[0] = 99; g.push(7)` | `saved0=[99, 2, 3, 4, 7]` | `saved0=[1, 2, 3, 4]` |
| same, nested if (`grow_nested`); then `h[0] = 99` | `saved1=[99, 2, 3, 4]` | `saved1=[1, 2, 3, 4]` |
| loop `last = c; c.push(i)` x3, then `c[0] = 42` | `last=[42, 0, 1, 2]` | `last=[1, 0, 1]` |
| while `kept.push(e)` then a push onto `e` in an if, x2, then `e[0] = 5` | `kept=[[5, 10, 20], [5, 10, 20]]` | `kept=[[1], [1, 10]]` |
| `outer(mut xs)` calls `byval(xs: [i64])`, whose `xs.push(77)` must stay local | `xs=[0, 1, 77, 2]` | `xs=[0, 1, 2]` |

Probe `rv_probe.spl` (Fable review, 2026-12-14): an argument read before a
later argument grows it.

| shape | seed | Stage 2 f2686b8 (expected) |
|---|---|---|
| `show(a, bump(a))`, `bump(mut x)` pushes 99 | `got=5` | `got=4` |
| `show2(c, c.push(5))` returns `x.len()*100 + y.len()` | `got=505` | `got=405` |

Raw outputs: `f1_seed.txt` and `f1_s2_803eb19.txt` in the handover directory.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_seed_array_legacy_pin`; `policy`).
