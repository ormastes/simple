# Stage 2: native cross-module file-view default argument unavailable

**Status:** investigating; failed-before real native build.
**Source:** afd525fe00bb032eb64c21502f132f4d093a9cdf.
**Producer SHA-256:** 5379acc4493e8b64b93637bc7152f898703442502b1508602a0c1e53f114b3b9.
**Target/backend:** x86_64-unknown-linux-gnu LLVM, core-c-bootstrap.
**Owner:** compiler cross-module default argument lowering; affected
src/lib/nogc_sync_mut/sffi/dynlib_exact_admission_v1.spl.
**Plan:** A2 / C2 / C5.

The full Phase 2 native build compiled 1,740 files and collected two HIR
failures, aggregate exit 1. This owner reported that read_only_file_view_open_v1
omits argument 5 whose default is not a call-site constant; a cross-module/native
call cannot evaluate it. The intended value is the exported 256 MiB
FILE_VIEW_DEFAULT_ADDRESS_SPACE_BUDGET_V1, not a new or relaxed budget.

Scoped source-compatible repair: pass the existing exported constant explicitly
at all three calls in the affected owner. Do not change read policy, admission,
or bounds. The compiler default-expression limitation remains open for other
callers. Run the existing dynlib_exact_admission_4os and file-view bounded
specifications with an installed runner; retain a native before/after failure
receipt. No provider qualification or closure is inferred from a successful
native compile alone.
