# LLVM llc optimization flags

Manual companion for `test/01_unit/compiler/backend/llvm_llc_opt_flag_spec.spl`.

| Compiler optimization | llc flag |
|---|---|
| None / Debug | `-O0` |
| Basic | `-O1` |
| Size / Standard / Speed | `-O2` |
| Aggressive | `-O3` |

Size policy belongs to the IR optimization pipeline; llc receives its supported
numeric level. Basic/Standard coverage was added with retained backend target
context V2. Execution on that stack remains blocked pending an admitted
source-compatible self-hosted runtime; this table is not a test-pass claim.


## Windows clang COFF object timestamps

The clang argv owner must add `-mno-incremental-linker-compatible` for both
Windows MSVC and Windows GNU targets. It must not add this driver flag to
Linux/Darwin or llc argv; non-Windows PIC behavior and existing MSVC behavior
are unchanged.

### Independent native toolchain fixture (2026-12-08)

Pinned LLVM-MinGW clang/LLD 23.1.1 (LLVM commit
`6dfe1677ab8dffbc6ec13d53a1e0215d75147689`) compiled one identical IR file
with a fixed source filename twice, separated by 2.1 seconds. The fixture
target was `x86_64-w64-windows-gnu`.

| Clang argv | COFF timestamps | Size | Byte comparison |
|---|---|---:|---|
| Control, no flag | 1796699634, 1796699636 | 606 B | Different only timestamp |
| Candidate flag | 0, 0 | 606 B | Identical SHA-256 |

Candidate object SHA-256:
`586fa851f8553425f8a70e8e48d24923c55e51f7884ff7a8b8a34d53ae6a80d6`.

Both control and candidate objects linked with pinned LLD and executed
with stdout `coff-native-ok` and exit 0. This verifies the actual clang
driver flag, not execution of the added SSpec or a rebuilt compiler.
The flag applies only to the clang-driven object path; llc and in-process
LLVM provider emission are separate routes and are not qualified by this
experiment. Full object reproducibility also requires independent source
filename metadata determinism.


The same unchanged IR fixture was independently repeated with the current
P3 toolchain LLVM-MinGW 20260922, clang/LLD 23.1.2 (LLVM commit
`85ac560262434c9ccfc0c183ec22d4138ed647fb`). The control timestamps were
1796699716 and 1796699718; both 606-byte candidate objects had timestamp
zero and exactly the same SHA-256 as the 23.1.1 candidates above.
Both linked programs again printed `coff-native-ok` and exited 0.
This is a standalone clang-driver result, not admission of the full shared
LLVM provider: the tested LLVM-MinGW prefix lacks the GNU shared import
library `libLLVM-23.dll.a`.
