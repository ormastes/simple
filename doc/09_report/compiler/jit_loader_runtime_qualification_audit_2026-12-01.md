# JIT/loader runtime qualification audit

Date: 2026-12-01. The full CPU/OS objective remains incomplete.
The previous goal turn made implementation progress: PR #13351 merged on
`release/1.0.0` at `cd5d57daee6d0f20aecdca0baff3a1dce6dbfe23`, retaining
14 passing focused interpreter scenarios and 86 expectations. Those unchanged
passing scenarios were not rerun during this audit.

## New artifact evidence

GitHub's release listing placed RC71 first, but RC73 has a later publication
time (`2026-12-01T08:35:17Z`). The RC73 binary, provenance and WA-log digests
match the published records. Its native `--version` and `--help` commands exit 0.
Version still prints `Simple v1.0.0-rc.1`; the digest identifies the artifact.

In this worktree, help returns `Core commands unavailable: generated CLI surface
is stale.` The current help owner deliberately emits this when source hashes
or help/dispatch parity fail. Which condition failed here was not isolated;
a source/worktree mismatch is not ruled out. This does not prove all commands
are absent: `run` dispatched and reached HIR lowering.

| Identified artifact | One canonical n=20 interpreter probe |
|---|---|
| RC71 MSVC, SHA prefix `3cc67ee3` | Exit 0, `fib20=6765`, actual-interpreter receipt, fallback false |
| RC73 GNU, SHA prefix `151be9ef` | Exit `0xC0000005` during HIR, no checksum/final receipt |

The fixture is the existing harness's recursive program with its n/label changed
from 28 to 20. Complete identities and the static fault boundary are in the
[incident record](../../08_tracking/bug/rc73_hir_recursion_artifact_crash_2026-12-01.md)
and [evidence SDN](jit_loader_runtime_qualification_audit_2026-12-01.sdn).
The existing Windows crash event maps to `lower_hir_expr + 0x249f`; the root cause
is not established. These observations neither fix current repository code nor
prove the historical RC72 crash had the same cause. No native build was launched.

## Installed execution environment and package audit

The checked host has LLVM-MinGW and ROCm Clang. `wsl.exe --list --quiet` reports
WSL not installed. QEMU, Java and Bun were absent from PATH and the checked
standard locations; this is not an exhaustive disk or remote-runner search.
Docker responds and its only listed context is `default`, reporting
`windows x86_64`. No Linux runner was found in that configured Docker context.
Existing native MCP/LSP executables are not substitutes for a compiler toolchain.

The complete RC71 `.spk` was downloaded and its SHA-256 matched
`805385cfe6000850f00d4a0c9e9d787d59317b0a7c56ec3283882e23146da545`.
It is a gzip/tar with 82,315 member records. Archive enumeration found zero
non-vendor members ending in `.a`, `.lib`, `.dll`, `.o`, `.obj` or `.smf`.
The package contains its compiler executable and repository sources, including
vendored import archives. Those external archives are not counted as owned
runtime implementations. No separately reusable native runtime/object cache was
found by this audit; the compiler executable's embedded host runtime is distinct.
The archive was inspected without extracting its full source tree or modifying
system toolchains. Merely downloading it does not qualify native cache reuse.

## Budget and remaining gate

The six native-build-attempt limit was already reached and reported in the
continuation landed through PR #13308 and retained in PR #13351. It remains
unchanged on this third consecutive gate audit. The two interpreter artifact
probes and read-only PE/crash-record analysis do not reset that budget.
A routine bug-claim reap was stopped after its long diagnostic window; its
partial printed messages are not treated as a completed maintenance verdict,
and no source-fix claim or bug-done mark was made.

Native qualification still requires a working source-aligned producer and an
explicit extension of the exhausted build budget. RC73's new failure does not
supply that prerequisite. Strict routing/receipts, compiler-owned admission,
publication lifetime, native closure/tier promotion, validated cache reuse,
32/64-bit target qualification and matched Bun/HotSpot measurements remain open
under the original plan. No easier subset is substituted for the full objective.
The next native repair/qualification cycle is blocked pending authorization;
full goal completion and production PASS are not claimed.
