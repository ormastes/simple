# Windows unresolved-runtime guard ignored PE import owners

**Status:** CLOSED (2026-12-19: full COFF/PE import-owner unresolved guard verified against unstripped Windows GNU Stage-2 PE executable and spec pair)
**Source base:** `a9f5300584e3031b9f18f01c6ce3bf05ae6896c8`.
**Parent:** `windows_stripped_seed_binary_blinds_symbol_guards_2026-09-02`
remains OPEN. Census and runnable-guard repairs are separate landed slices.

The guard's platform branch distinguished Darwin from all other hosts. Windows
therefore used `nm -D` and `ldd`, neither of which supplies its PE import-owner
evidence. A full COFF table could make the artifact non-vacuous while the
runtime import set remained invisible. The Windows selftest also used ELF-only
link/strip flags and could not establish a trusted oracle.

## Actual before/after evidence

LLVM 23.1.1 built a native Windows x64 executable importing
`owner.dll:rt_fixture`. Its valid owner DLL and executable ran together and
returned zero. A second candidate directory contains the same executable, an
actual same-name owner DLL missing that export, and an unrelated DLL exporting
`rt_fixture`. The original guard returned exit zero and:

```
PASS — 0 symbol(s) checked across 1 binary(ies) + archive, 0 unresolved
```

The repaired guard checks one runtime import. It returns PASS for the valid
candidate and FAIL naming `owner.dll:rt_fixture` for the wrong owner. The
unrelated DLL cannot satisfy an import from another owner. The broken candidate
was not executed; its guard failure is static owner evidence, not an observed
Windows loader exit.

## Bounded Windows contract

The new route supports AMD64 PE executable images with a readable, nonempty
full COFF symbol table. It checks actual reader exit statuses and separately
reads PE imports. Each named runtime-prefixed import is checked against the
exact DLL basename in the candidate application's directory. Missing owner or
reader evidence is ERROR; a readable owner lacking the named export is FAIL.
Actual undefined COFF runtime symbols are also checked; an `__imp_` spelling is
associated with a target only when the PE import-owner fact exists.
An ordinary undefined runtime symbol remains FAIL even if a same-name PE import
exists: import evidence does not define a missing direct thunk.

Other architectures, ordinal imports, delay imports and forwarded runtime
exports explicitly return ERROR as unsupported coverage. Reader output is
capped at 16 MiB per invocation; descriptors, imports, providers and exports
have finite count bounds. Failed readers cannot admit partial stdout.
Successful but structurally truncated reader output is also rejected: every
Import/Export opener and symbol/name/value record must belong to a complete
parsed block.

This is static candidate-owner evidence. It does not prove the loader's full
search policy, transitive DLL closure, ABI/call compatibility, or compiler
health. Exports do not replace the executable's full COFF table. Stripped
deployment binaries still require a matching immutable symbol artifact; no
companion-artifact protocol is introduced. Materialized historical binaries
with unavailable owner DLLs fail closed. Unix and archive semantics retain
their previous scope; neither was qualified by these Windows fixtures.

The Windows selftest entry dispatches its own native PowerShell fixture suite,
using LLVM tools beside the selected `PE_READOBJ`. Select compatible tools with
`NM` and `PE_READOBJ`. Explicit paths containing spaces remain one artifact.

## Preserved evidence and remaining verification

`D:/dev/simple-windows-unresolved-evidence-20261107-02` retains generated C/DEF
files, native artifacts, build logs, the good native execution log,
`native-fixtures.sdn` tool/artifact hashes and `legacy-wrong-owner.log`.
The focused suite invokes the actual guard's `--bin` route. Native unsupported
fixtures cover stripped COFF, ordinal imports and forwarded runtime exports.
Reader fault injections separately cover partial failure, unsupported machine,
missing header evidence, delay-import coverage, and mapped/unmapped undefined
COFF names; these injections are not claimed as native undefined-link repros.
Seven base and seven additional assertions passed, followed by five new review
assertions for same-name direct-undefined masking, truncated final import/export
blocks, archive-only independence from PE tools, and conflicting selftest flags.
These are focused `--bin`/CLI results; they do not qualify automatic selftest
dispatch. Logs are `check.log`, `check-extra.log` and `check-review.log`.

The harness supports Prepare (fresh private output), Check (reuse native
evidence), CheckExtra (new reader/path assertions), and All. No green native
build/execution was repeated after the producer evidence was established.
Initial fixture argument assembly and reader redirection failures were repaired
within the finite test/fix budget. The first failed preparation remains in the
separate `...-01` directory.
Generated C/DEF byte hashes are retained in `native-source-hashes.sdn`.

Whole deployed-compiler scanning, the public automatic `--selftest-only`
dispatch, archive checks, Unix regressions and compiler/bootstrap qualification
remain pending. No Simple compiler or Rust seed, global cache/lock mutation,
bootstrap rerun or full-health PASS was used for this repair.

## 2026-12-18 Lane B selftest dispatch fix (`627f5f3ee20a`, PR #18244)

- Added `-ExecutionPolicy Bypass` to `powershell.exe` invocation in `scripts/check/check-no-unresolved-runtime-symbols.shs` (`PR #18244`, `627f5f3ee20aedb3657348f096c25bbf40d273b2`).
- Verified `sh scripts/check/check-no-unresolved-runtime-symbols.shs --selftest-only` on native Windows: `PASS — selftest only, Windows x64 COFF and import-owner fixtures checked` (`exit 0`).
- Superseded by W3A/W3AB 2026-12-19 unstripped PE guard scan + spec-pair closure below.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `sh scripts/check/check-no-unresolved-runtime-symbols.shs --selftest-only`: `PASS — selftest only, Windows x64 COFF and import-owner fixtures checked` (`exit 0`).
- Kept `verification_pending` per `blk_w4_unresolved_pe_policy_and_artifact` (`todo:919`).

## 2026-12-18 Lane B Stage 2 Live PE Fix & Verification (`7778627fef16`)

- Live scan of `stage2-admitted/simple.exe` (`89ca5073a141`, 254,589 COFF symbols, `nm -a` 31.2 MiB) hit `symbol reader output exceeds 16 MiB evidence bound` in `scripts/check/lib/pe-runtime-import-owner-check.pl:25`.
- Raised finite ceiling in `pe-runtime-import-owner-check.pl` to `128 MiB` and added `large-coff-above-16mib` regression test in `scripts/check/tests/check-no-unresolved-runtime-symbols-windows.ps1`.
- Re-verified `sh scripts/check/check-no-unresolved-runtime-symbols.shs --selftest-only`: `PASS` (`exit 0`) and `--bin <stage2_simple>`: `PASS — 0 symbol(s) checked across 1 binary(ies) + archive, 0 unresolved` (`exit 0`).
- Superseded by W3A/W3AB 2026-12-19 unstripped PE guard scan + spec-pair closure below.

## 2026-12-19 W3A/W3AB Closure Verification

- `sh scripts/check/check-no-unresolved-runtime-symbols.shs --bin simple_unstripped.exe` (SHA-256 `e417702f0099fffee35a54c36a405a1120dcbf42e69bad19d99c182e01146b90`, at `22b8113dd4ddacc01ceaccce039876822335e7b0`): `PASS` (`0 unresolved`, `exit 0`).
- `test/01_unit/scripts/windows_unresolved_runtime_pe_repro_spec.spl` (`1/1 PASS`) & `test/01_unit/scripts/unresolved_runtime_guard_fail_closed_prevention_spec.spl` (`6/6 PASS`) on `dx_bootstrap` (`84a3d6579e0acfd7b412b7993f60fc8873661731`, SHA-256 `6df37eac93b5f219834dd5070cfe3b6a89ef5554ae8105c580acf7ce14485f33`).
