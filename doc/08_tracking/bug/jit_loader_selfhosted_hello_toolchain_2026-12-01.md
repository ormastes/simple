# Self-hosted Hello probe blocked before qualification

Status: OPEN. Observed 2026-12-01 on Windows x86-64; not a demonstrated defect
in the candidate JIT/loader edits.

Producer: retained pure-Simple Stage 2 executable SHA-256
`658d1176189bcc0f07798c4498c157b95b6e19357818f465e4242f2c2f1607ee`.
Source: release lane at `2cabf707dd7f6e6ed023117cf544e4c10ef5cfec`.

Reproducer: create one `fn main() -> i32` printing `jit-loader-hello`, then use
`native-build --source build/jit-loader-evidence/hello-source --entry-closure
--entry build/jit-loader-evidence/hello-source/hello.spl --target
x86_64-pc-windows-msvc --runtime-bundle core-c-bootstrap --threads 2
--cache-dir build/jit-loader-evidence/hello-cache --output
build/jit-loader-evidence/hello.exe` with the receipt-matched runtime directory.

Observed: parse/MIR workers completed one unit with no failed modules, but
codegen failed C-compiler verification: `stdlib.h` was missing from both generic
Clang include searches. No standard MSVC SDK installation was found. This is
an environment prerequisite failure, not a failed candidate assertion.
The same log rejects the retained-manual wrapper's line-2 workaround annotation
because it does not immediately precede the affected block; diagnose this
independently rather than deleting or bypassing the guard.

An explicit installed LLVM-MinGW CC / GNU-target diagnostic used a separate
cache and was stopped by its supervisor after more than 12 minutes without an
executable or output run. Parse/MIR completed, then the log reported incomplete
workaround coverage and delegated codegen without a terminal result. Despite
the one-file source root, its inventory log reports
decode progress against 15,441 records, twice at each displayed milestone.
Investigate whether retained source identity is unnecessarily rescanning unrelated
records. No before/after regression ratio or current-source cause is established.

Required next evidence: complete and diagnose GNU runtime/link composition;
a successful identified
native Hello compile and output run; then the canonical runner's green/red/zero
calibration and real candidate specs. Preserve caches and failed logs; do not
substitute the Rust seed or weaken admission. See the
[status report](../../09_report/compiler/jit_loader_optimization_2026-12-01.md).

Continuation correction: the sixth, direct in-process probe did produce a
738-byte object, start linking and compile runtime C items 1–2 of 45 before
the supervisor stop. A sampled native wait does not demonstrate a deadlock.
Do not classify this incomplete link as a demonstrated codegen failure.
