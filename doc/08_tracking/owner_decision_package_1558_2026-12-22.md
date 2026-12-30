# Owner Decision Package — todo 1558 (architecture rule audit: two Perl lock primitives)

Date: 2026-12-22 · Lane: od-m · Branch base: `origin/release/1.0.0` @ `b9e7b13b4780`
Row: `doc/08_tracking/todo/todo_db.sdn` row 1558 (P3, bug, open)
Linked bug: `doc/08_tracking/bug/db/architecture_rule_audit_2026-08-10.sdn` /
`doc/08_tracking/bug/architecture_rule_audit_2026-08-10.md` (status open,
updated_at 2026-12-19), blocked on owner decision **`qmp_w3_owner_policy`**
(awaited at bug doc line 220).

This package does **not** port, exempt, or delete anything. It assembles the
evidence and the options for the owner decision.

---

## 1. The rule (what the policy says)

- `CLAUDE.md:57`: "**ALL code in `.spl`/`.shs`** — no Python/Bash (except the
  sanctioned bootstrap `.sh` scripts listed in `.claude/rules/bootstrap.md` and
  pre-p2 bootstrap trust gates, which keep a Simple twin for p3+)".
- `.claude/rules/language.md:9`: "ALL code in `.spl` or `.shs` - No Python, no
  Bash (except 3 bootstrap scripts in `scripts/`)".
- Existing documented exemptions, both in `.claude/rules/bootstrap.md`:
  - **Sanctioned bootstrap shell scripts** (line 12): the 7–8 named
    `scripts/bootstrap/*.sh` paths, enforced by an allowlist in
    `scripts/check/check-repo-hygiene.shs`.
  - **Python phase policy** (lines 501–515, owner 2026-11-27): Python allowed
    only pre-Phase-2; documented exceptions for embedded-host/protocol-bound
    scripts (`renderdoc-*.py`, `tools/jupyter/`); `INDEPENDENT_ORACLE`
    exception (line 690) with a census at
    `doc/08_tracking/todo/python_phase_census_2026-11-27.md`.
- **No equivalent exemption mechanism exists for Perl.** The hygiene gate's
  forbidden-extension scanner (`scan_forbidden_extension_files`,
  scripts/check/check-repo-hygiene.shs:28) finds only `*.py` / `*.bash` /
  `*.sh` — `.pl` is not scanned at all, so the rule violation is currently
  unenforced and invisible to CI.

## 2. The two violations (cited)

Bug doc Finding 1 (`architecture_rule_audit_2026-08-10.md`, "Finding 1 — two
new Perl scripts violate 'ALL code in .spl/.shs'"), added by `9a0cfd1e5d6`
("fix(bootstrap): harden staged native compilation"):

1. **`scripts/check/lib/portable-hardlink-lock.pl`** — 519 lines (verified
   2026-12-22). Atomic `link(2)` create-or-fail locking with:
   - `sysopen(..., O_RDONLY | O_NOFOLLOW)` + `stat`/`lstat` dev:ino identity
     (lines 18–24, 64), `Digest::SHA` content digest (line 19/24);
   - PID-liveness via double `ps -o lstart=` snapshot bracketing a `pgid` read,
     `kill(0, ...)` with `EPERM` vs `ESRCH` distinction (lines 247–257) —
     explicitly anti-PID-reuse-TOCTOU;
   - `/proc/<pid>/stat` starttime/pgrp traversal and MSYS `winpid` birth
     identity (lines 92–120, 262–266);
   - `alarm`-bounded observer reads.
2. **`scripts/check/lib/portable-session-exec.pl`** — 92 lines (verified
   2026-12-22). `setsid()` a new session leader and `exec` into it, with a
   fork fallback for the legitimate `EPERM` case (caller already a
   process-group leader), so lock ownership binds to an independently
   recoverable session.

Both are **live dependencies**, not dead files: referenced by
`scripts/check/lib/portable-process-lock.shs` (orchestration layer, already
`.shs`, dispatching via `PORTABLE_LOCK_ATOMIC_HELPER_PATH`),
`scripts/check/check-bootstrap-portability.shs` (`perl -c` syntax checks at
lines 85–87 plus live identity probes at 89–100),
`scripts/bootstrap/bootstrap-from-scratch.sh`, `resume-stage2-from-cache.sh`,
`resume-stage3-from-admitted.sh`, `promote-stage4-local.shs`,
`clean-bootstrap-cache.shs`, and 5+ contract/bootstrap test scripts.

Contract coverage a port must keep green (not a substitute for the missing
multi-OS differential suite):
`test/01_unit/scripts/portable_process_lock_test.shs`,
`portable_process_lock_exit_owner_test.shs`,
`portable_process_lock_macos_observer_test.shs`,
`portable_process_lock_windows_birth_test.shs`,
`portable_session_exec_contract_test.shs`,
`scripts/bootstrap/tests/portable-lock-*.shs`.

## 3. Scope reality check (2026-12-22)

- The two files are the **new-tonight violation** the bug was filed for; the
  2026-11-30 update established the scope is wider: `git ls-files '*.pl'
  '*.py'` excluding vendor at `b9e7b13b4780` now shows **63 `.pl`** (33 in
  `scripts/bootstrap`, 15 in `scripts/check`, 8 in `test/01_unit`, 4 in
  `scripts/resource`, 3 in `test/00_unit`) and **247 `.py`** (90 in
  `scripts/check`, 37 in `test/05_perf`, 33 in `scripts/bootstrap`, …) —
  the `.py` count has more than doubled since the doc's 121 (Python grew under
  the documented pre-p2/indigenous-oracle policies, separate census).
- Owner decision framing therefore has two levels: (a) disposition of the two
  lock primitives (this row), (b) whether the disposition template generalizes
  to the remaining script-tier Perl/Python (the doc's 2026-11-30 "port program
  for the whole set" alternative).

## 4. Options with evidence

### Option 1 — Scoped, documented exception for exactly these two files
The bug doc's own addendum recommendation ("grant a scoped, documented
exception … on the grounds that they are an intentionally-minimized
atomic-primitive layer beneath an already-conforming orchestration layer"),
re-quoted verbatim in the 2026-11-11 triage grant addendum.

- **Mechanism**: add a "Perl exceptions" section to `.claude/rules/bootstrap.md`
  (mirroring the Python exceptions block at lines 511–515), naming the two
  files and their rationale; optionally extend
  `scan_forbidden_extension_files` in check-repo-hygiene.shs to scan `*.pl`
  with a fingerprint allowlist of exactly these two paths, so the exception is
  machine-enforced rather than prose-only.
- **Pros**: immediate; zero risk to live bootstrap locks; follows an existing
  owner-precedent pattern (Python exceptions, sanctioned `.sh` allowlist);
  makes the rule hole explicit, sized, and greppable.
- **Cons**: leaves two non-`.spl`/`.shs` files in-tree indefinitely; does
  nothing for the other 61 `.pl`; the rule text in CLAUDE.md/language.md needs
  a pointer to the exception list to stay truthful.

### Option 2 — Port (replace) with `.shs` + pure-Simple runtime primitives
- **Feasibility evidence (in-tree)**: the atomic create-or-fail hardlink
  already exists pure-Simple — `src/lib/nogc_sync_mut/io/file_ops.spl:597`
  `file_hardlink()` wraps `rt_file_link_create_excl_no_follow`
  (atomic `link(2)`, no-follow, identity-verified, false on existing
  destination). The orchestration layer around the primitives is already
  `.shs` (`portable-process-lock.shs`). The bug doc addendum confirms `ln`
  gives the same atomic create-or-fail and the double-snapshot liveness pattern
  is expressible via command substitution.
- **Real gaps** (from the 2026-11-29 update and source grep): `stat` dev/inode
  flags differ GNU (`-c`) vs BSD/macOS (`-f`) — needs a platform-detect shim;
  `kill(0)` `EPERM`-vs-`ESRCH` is **not** portably distinguishable from POSIX
  `kill -0` (needs a small runtime FFI twin or a per-OS helper);
  `setsid()` + `EPERM` fork fallback and signal forwarding need runtime
  support; MSYS/Windows native birth identity and Darwin observer verification
  are platform-specific.
- **Mandatory safety gate** (bug doc, both addenda): run the full multi-OS
  differential lock-race suite side-by-side against the Perl original —
  N-simultaneous-acquire (exactly one winner per round), kill-and-reclaim
  (stale lock recoverable), clean-exit-release — **before** any `.pl` is
  deleted. A blind transliteration of live bootstrap-lock atomic primitives is
  explicitly documented as the wrong move.
- **Pros**: rule becomes true for the bootstrap lock path; primitives get
  pure-Simple runtime twins.
- **Cons**: largest effort (row estimate 120/210/360 min is for disposition,
  not a full port); requires the differential suite across ≥ Linux/macOS/
  Windows/FreeBSD; risks concurrent-session bootstrap corruption if rushed;
  session-budget recommendation in the bug doc is to reserve it for a lane
  with that budget.

### Option 3 — Retire the dependency (redesign callers, then delete)
Change `portable-process-lock.shs` call sites so the two atomic primitives are
no longer needed — e.g. a single runtime-backed lock primitive (flock-style via
an FFI twin) replacing hardlink+session-exec semantics.

- **Pros**: removes the files outright instead of excepting them.
- **Cons**: redesigns live bootstrap-lock semantics on 12+ callers; the
  hardlink+session design exists precisely for crash-safe stale recovery and
  independently-recoverable lock ownership across runtimes; equivalent-or-
  better semantics must be proven by the same differential suite. Highest
  risk, least incremental.

### Option 4 — Full script-tier port program (generalizes the decision)
The 2026-11-30 alternative: a documented port program (with differential
tests) for the whole 63 `.pl` (+ Python census reconciliation) set.

- **Pros**: one decision makes the `.spl`/`.shs` rule actually hold repo-wide.
- **Cons**: multi-week program, far beyond this row; should be a separate
  tracked initiative spawned by whichever of Options 1–3 the owner picks for
  the two-file question.

## 5. Decision requested (`qmp_w3_owner_policy`)

1. Pick the disposition of the two files: **Option 1 (scoped exception,
   recommended by the bug doc's own addendum)**, Option 2 (port, with the
   differential-suite gate), or Option 3 (retire).
2. If Option 1: approve the mechanism (bootstrap.md exception section +
   hygiene-gate fingerprint allowlist) and the rule-text pointer updates.
3. Decide whether the disposition template generalizes to the remaining
   script-tier Perl (63 `.pl`) — new initiative row, or deferred explicitly.
4. On decision, the bug row can move from `open/blocked` to a concrete
   fix-lane assignment, and todo row 1558 closes with the decision reference.

## 6. Evidence index (all verified 2026-12-22 on `b9e7b13b4780`)

- Bug doc: `doc/08_tracking/bug/architecture_rule_audit_2026-08-10.md`
  (Finding 1; addendum; line 220 owner-decision await; 2026-11-29/11-30
  updates)
- Rule text: `CLAUDE.md:57`, `.claude/rules/language.md:9`,
  `.claude/rules/bootstrap.md:12,501-515,690`
- Files: `scripts/check/lib/portable-hardlink-lock.pl` (519 lines),
  `scripts/check/lib/portable-session-exec.pl` (92 lines)
- Live-dependency grep: 12+ scripts reference the two `.pl` files (list in §2)
- Hygiene gate gap: `scripts/check/check-repo-hygiene.shs:28` scans no `*.pl`
- Pure-Simple primitive: `src/lib/nogc_sync_mut/io/file_ops.spl:597`
  (`file_hardlink` → `rt_file_link_create_excl_no_follow`)
- Contract tests: `test/01_unit/scripts/portable_*_test.shs` (6 files),
  `scripts/bootstrap/tests/portable-lock-*.shs`
- Scope counts: `git ls-files '*.pl' → 63, '*.py' → 247` (vendor excluded)
