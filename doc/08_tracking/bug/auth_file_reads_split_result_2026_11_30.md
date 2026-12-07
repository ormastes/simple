# Auth file readers use the synchronous File API and handle read failures

- **Status:** FIXED (P2)

Bug: `auth_file_reads_split_result_2026_11_30`. Requirement:
`REQ-SECURITY-AUTH-FILE-RESULT`.

The original whole-run source-comment evidence on `edb548cd1500` reported two
failed examples in `gc_async_mut/security/auth/credential_store.spl` and two in
`gc_async_mut/security/auth/env_config.spl`. Strict HIR rejected `.split()` on
`Result`. Both no-GC counterparts contained the same callsites.

The source assigned `file.read_text(path)` directly to `content`, then split it.
A preceding existence check cannot remove read failure. Deeper execution also
showed that generic asynchronous `std.io.file` does not provide module-level
`exists`/`read_text` methods. Its asynchronous provider is not the synchronous
one-shot `File` API these auth methods require.

All four owners now import the defining synchronous `File` implementation.
The GC file facade already reexports this same one-shot implementation, so the
explicit internal import documents the blocking file boundary without changing
global configured-family selection. Calls use `File.exists` and `File.read`.
The credential helper returns an empty value on a failed read, preserving its
optional lookup contract. Environment-template loading returns a descriptive
`Err` containing the template path; it does not parse an error or panic.

The focused regression prepends each exact owner source to a real contract
snippet, matching `build_spl_doctest_code`. It does not import private helpers
from another module or wrap the top-level example in a closure. The fixture
checks missing paths, an invalid-UTF8 file that exists but fails text decoding,
and valid input. Credential success produces an opaque valid handle; template
success retains required definitions, optional defaults, and optional absence.

Evidence is retained under
`build/verify/windows-whole-tests-20261130/auth-file-results/` in the common
checkout. Cycle 1 staged snippets outside the fixes checkout, causing the seed
to resolve dependencies from the common checkout. Those results were discarded
as invalid scope. Cycle 2 staged snippets under the tested checkout: all eight
original examples exited 0, while deeper contracts exposed the unavailable
generic synchronous `File` binding. Cycle 3 used the defining File owner: all
four explicit-provider contracts exited 0 with their completion markers.

Executable regression:
`test/02_integration/security/auth_file_read_results_spec.spl`.
Manual companion:
`doc/06_spec/02_integration/security/auth_file_read_results_spec.md`.
The durable regression ran once through the canonical default Simple runner:
four total, four passed, zero failed, outer exit 0, 113.2 seconds elapsed.
Its source-body scenarios consumed 56.83 seconds. The canonical direct-source
`sspec-maintain documentize` command subsequently regenerated the manual in
126.0 seconds and reported one complete document and zero stubs. Review found
the four visible workflows, folded executable reproductions, current source
identity, and explicit phase and blocking-I/O limits. Advisory evidence and
maintainability findings remain visible rather than being suppressed.
The final uncached `scan --deny-severity blocker` exited 0 in 129.4 seconds:
current mirror, score 93/100, five findings and zero blockers. No green runtime
tests were rerun during manual generation or scanning.

Validation uses local P1 build
`156d68b87ed07d900f0ee4b354a390bd026bf5f0` and the canonical Simple runner, with
the Rust-runner override unset. MC/DC evidence remains unavailable on this seed;
these focused diagnostics do not assert production or release qualification.

Provider input/output/cache token usage and a comparable per-bug cohort are
unavailable in the session. No usage estimate or ratio is invented. Merged
closure remains the parent campaign's responsibility.

## 2026-12-07: Verified and closed (goal-a2-a2-5)

Verified landed synchronous `File.exists`/`File.read` match repairs in both GC and no-GC auth
owners (`ef2bdde7a6a`) on ARM64 Linux (seed T0/SSpec `--mode=interpreter`):
- `test/02_integration/security/auth_file_read_results_spec.spl`: 4 total, 4 passed, 0 failed
- `test/02_integration/security/nogc_async_auth_file_read_results_spec.spl`: 4 total, 4 passed, 0 failed
