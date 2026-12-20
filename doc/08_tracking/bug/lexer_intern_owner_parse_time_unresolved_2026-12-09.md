# Lexer interner owner check: native parse-time cost unresolved (2026-12-09)

Status: open.

#15609 put an owner check on every interned token in
`CoreLexer.char_slice` (`src/compiler/10.frontend/core/lexer_struct.spl`).
Its first measurement showed `test_runner_new` parse +2 % (base 32.65 /
33.05 s, fix 33.35 / 33.77 s). The follow-up cut the per-token work to one
extern read plus one compare (see the 2026-12-09 fast-path section of
`parse_phase_rss_growth_2026-12-07.md`), then re-measured 6 runs per side,
alternating, from one checkout: medians #15609 34.39 s, fast path 35.56 s,
pre-#15609 34.4-34.7 s (2 runs). Within-side spread (33.6 to 53.5 s) came
from host load (~20 on 20 cores, other sessions) and swamps a 2 % effect.

Still needed: a quiet-host A/B (or CPU time rather than wall time) of the
three stage2s on the same pin, at least 5 runs per side. If the fast path
still costs time there, the next step is making the owner read inlinable
(a runtime-exported generation word read without a call), not dropping the
per-lookup check, which the hit path needs for soundness.

Logs: `/home/yoon/dev/lexer-intern-owner-logs/fast-*.log` (host-local).
