# C epoll token table is process-wide and lossy for large fds (2026-11-28)

Status: FIXED (Linux epoll verified 2026-12-01)

The C backend stores tokens in a growable per-loop `RtEvLoop` table and clears
each token on deregistration. An fd without a token reports the fd across the
C, Rust and interpreter implementations. An error or hangup alone reports
read readiness.

## Linux verification

The real epoll selfcheck passed on x86-64 Linux 6.18.58.1 (WSL2) with GCC 13.3,
`-DNDEBUG` and a soft `RLIMIT_NOFILE` of 70000. It checks distinct tokens for
the same socket in two loops, deregistration and re-registration, and token
round-trip on a descriptor at or above 65536. The same selfcheck built against
the pre-fix runtime at `1f1ebb6212457390febcb8c48cc81ea0a2db5fb6` failed the
assertion for the first loop's token and exited 1. The kqueue backend was
outside this Linux run.

## Original report

`src/runtime/runtime_native.c` keeps `poll_tokens_by_fd[65536]` for the epoll backend:
- one table per process, not per loop: the same fd registered in two loops with
  different tokens keeps only the last token for both;
- `rt_event_loop_deregister` does not clear the slot (harmless for polling, stale data);
- for fd >= 65536 the token is silently the fd number, not the registered token;
- an unregistered fd reads token 0 in C but the fd in the Rust runtime (`net.rs`
  `unwrap_or(handle)`), an unspecified cross-lane difference. Pick one.

Fix: store the token in the epoll event itself (a small per-loop registration table
keyed by (epfd, fd), or `epoll_event.data.ptr` to a registration record) and clear it on
deregister. Also state in the doc comments that error/hangup-only events report Read.
Also lockless-by-default applies: the existing statics are unsynchronised; per-loop state
removes the need for a lock.
