# COFF file symbol metadata differs for identical native capsule (2026-12-08)

Status: OPEN. Independent of the Windows GNU clang timestamp flag fix.

Hosted Phase2 checkpoints 47846387764 and 47919280940 used the same source
commit 2985ceeabd5352002c5c1ad5e3755310ddeb9d4c and recorded the same capsule
for lib.math. The retained object paths are:

- cache/phase2/s10c2dfd27c60089f5dbab215fd010a71/aot-7e49dfb0850b11e7bbc16fa0465c28c60dcbedc68ee0dc0e148abe97feafc612.o
- Diagnostic artifacts 16102747968 and 16127174116 respectively.

| Run | Size | Object SHA-256 |
|---|---:|---|
| 47846387764 | 16499 B | 29bccd2cb39e70dd2b1d15dc4de63349de3c90cbb8a923b93d1f2171337b9262 |
| 47919280940 | 16481 B | 6e356862e01971048685239a9f99b164e40e25f31d0af4803cc661a689646a8a |

Both capsule receipts authenticate their own object bytes. LLVM readobj
reports identical sections and relocations (69 sections); the only symbol
difference is the COFF .file auxiliary record at symbol index 214:
app.cli.bootstrap_main.spl (two auxiliary records) versus lib.math.spl (one).
All 145 non-file raw symbol/auxiliary entries and string tables are identical.
The bytes between the 20-byte COFF header and symbol table offset 11338
are identical (SHA-256 fac72a2a4b6ef85d55509dfb871f4930af92576546671962537a9478ec7b0e2c).
The header also differs in timestamp and associated symbol-count field.

This establishes metadata-only nondeterminism, not missing code or changed
functional symbols. The precise producer path choosing the entry filename
versus module filename has not been isolated. Do not rewrite or normalize
object bytes, alter source ownership, or claim full byte reproducibility from
the clang timestamp flag alone. A matched same-module test must isolate the
actual provider and source_filename owner, verify object and symbol metadata
with stable source facts, and execute the resulting native artifact.
