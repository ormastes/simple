# RSS watchdog session helper: `cc` (GCC) + mold cannot link under the Stage 3 VM cap

- **Severity:** P2 (a 6 GiB Stage 3 dies before compiling anything)
- **Found:** 2026-12-15, Stage 3 resume of lane `work/free-me-copyback-20261215`
- **Component:** `scripts/resource/process-tree-rss-watchdog.pl:726` (`install_session_helper`)
- **Status:** open

## Reproduction

Stage 3 resume with `SIMPLE_BOOTSTRAP_STAGE3_PROCESS_MAX_MIB=6144` (Fable A1/A6), first
admitted try:

```
mold: cannot reserve 8589934592 bytes of virtual memory
collect2: error: ld returned 1 exit status
rss-guard: session installation failed: session helper compilation failed at .../process-tree-rss-watchdog.pl line 751.
status=session-helper-install-failed  exit_status=89  peak_rss_kib=0
```

Standalone, under `ulimit -v 6291456`: `cc`, `clang` and `clang-23` all fail in mold;
`clang -fuse-ld=lld` succeeds.

## Cause

**Primary defect: it violates the never-GCC rule** (toolchain is clang + lld). The VM-cap
failure is how it surfaced; a clang + lld default fixes both.

The helper is compiled with `$ENV{CC} || 'cc'`. On this host `cc` is
`aarch64-linux-gnu-gcc-13` (GCC, against the never-GCC rule) and the default linker is mold,
which reserves an 8 GiB address-space arena. The Stage 3 per-process virtual-memory cap makes
that reservation fail.

## Fix direction

Default the helper compiler to clang with `-fuse-ld=lld` (or the pinned LLVM toolchain from
`scripts/setup/llvm-toolchain-env.shs`), not `cc`. Lane workaround: `CC` pointing at a wrapper
`exec clang -fuse-ld=lld "$@"`.

**Lane note (try 18):** a `CC` wrapper changes the Stage 2 tool authority
(`tool=clang` line of `tool-authority-before.txt`) and the resume refuses with "Stage-2 tool
authority changed since admission". What works: `CC` = the admitted clang path
(`/home/yoon/dev/llvm/install/bin/clang`) plus `CCC_OVERRIDE_OPTIONS=+-fuse-ld=lld`, which
links under `ulimit -v 6291456` and leaves the authority unchanged.
