# Native runtime path rejects archives without optional lifecycle hooks

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status (2026-07-15):** source implemented; fresh native-all bootstrap
execution remains pending.

The native runtime selector rejected the established Vulkan-capable
`libsimple_runtime.a` because it required optional `__simple_runtime_init`,
`__simple_runtime_shutdown`, `rt_cli_arg_count`, and `rt_cli_arg_at` symbols.
Its existing `test_runtime_path_cli_archive_does_not_require_optional_lifecycle_hooks`
fixture intentionally omits those symbols and requires selection.

The selector now requires only the fixture's ABI contract. Small applications
that need argv use the aggregate `rt_cli_get_args` owner rather than assuming
the optional scalar argv functions. A fresh native-all bootstrap deployment is
still required before the pure-Simple Stage2 compiler can consume this source
fix.

The same daemon rebuild exposed three versioned glibc termios functions being
misclassified as stub candidates. They are now shared system symbols, so libc
resolves them during the final link instead of generated fallback objects.

Strict daemon linking then exposed that the Vulkan runtime archive declared no
`rt_volatile_read/write_u{8,16,32,64}` owners. The runtime now provides those
primitive volatile operations directly; application code continues through the
existing `app.io.volatile_ops` facade.


## Triage 2026-11-25 (work/p2w4-af-20261125)

The "Open 2026-09-16 — needs owner triage" header is stale bookkeeping; the
2026-07-15 status records the selector fix as source-implemented with a
fresh native-all bootstrap deployment still required before the pure-Simple
Stage2 compiler can consume it. That deployment/verification step needs a
full native-all bootstrap, which this session cannot perform (Windows host,
pinned Rust seed v1.0.0-rc.1 as the only binary, no cargo or bootstrap
builds permitted in this lane). Status unchanged: source implemented,
bootstrap execution verification pending. Not independently re-verified
here.
