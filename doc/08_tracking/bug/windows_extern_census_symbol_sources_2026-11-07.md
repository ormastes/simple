# Windows extern census: platform symbol-source acquisition

**Status:** CLOSED (2026-12-19: full COFF symbol-source census verified against unstripped Windows GNU Stage-2 PE executable and spec pair)

Note: historical umbrella `windows_stripped_seed_binary_blinds_symbol_guards_2026-09-02` is tracked separately.

At source base `0dd1df0250ae3dba932654653cba0748a188b563`, the census selected a
Linux deployment path and silently collected no system-provider symbols on
Windows: every `/lib/x86_64-linux-gnu/*.so` candidate was absent. Its primary
`nm | awk | sort` pipeline also discarded the producer's failure status.

The repair selects a Windows `.exe` deployment (or explicit `SIMPLE_BIN`),
checks the actual symbol-reader exit status, and requires a nonempty COFF
symbol table before applying the existing minimum of 100 defined symbols.
`EXTERN_CENSUS_NM` and `EXTERN_CENSUS_READOBJ` select compatible tools without
changing global PATH. A floor below 100 cannot disable the non-vacuity guard.

Windows system-provider evidence comes from the named exports of the actual
`SystemRoot/System32/ucrtbase.dll`, optionally selected explicitly with
`EXTERN_CENSUS_WINDOWS_CRT`. Missing/unreadable/non-DLL/empty provider evidence
stops classification. Its separate `windows_crt_export` tier establishes only
that the inspected CRT advertises a name. It does not prove this compiler's
imports, ABI compatibility, resolution of all forwarders, or successful use of
every exported function. Linux provider collection retains its existing scope;
Darwin and other Unix provider discovery remain separate work.

The parent report's historical suggestion to substitute PE exports for the
primary executable census is insufficient: exports omit internal definitions.
No such fallback is implemented. A stripped deployment still needs an immutable
matching unstripped/symbol companion artifact, or an unstripped executable,
before a complete primary census is possible. This slice does not implement
that artifact pipeline or repair the separate unresolved-symbol guard.

## Executed focused evidence

On native Windows x64, LLVM 23.1.1 built three private C fixtures and all three
executables returned zero. No Simple compiler or Rust seed was executed.

- Unstripped fixture: 152 COFF symbols, including a private definition; admitted.
- Stripped copy: zero COFF symbols but 150 named PE exports; rejected.
- CRT fixture: `malloc` and `free` linked with Windows SDK
  `10.0.26100.0/ucrt/x64/ucrt.lib`, then executed successfully against the host
  CRT. This validates these two concrete functions only.
- Focused acquisition assertions also passed for deployment selection with
  spaces, explicit override, failed `nm` despite plausible partial stdout,
  forbidden zero floor, actual CRT names/separate tier, and missing CRT error.
- Review found an overflowing decimal-floor bypass and incomplete successful
  COFF-header admission. New focused negatives passed for an oversized floor,
  missing symbol pointer and missing executable-image flag. Positive admission
  of the real full-COFF fixture also passed with the stricter checks.

Preserved evidence directory:
`D:/dev/simple-windows-census-evidence-20261107-01`.
`native-fixtures.sdn` records source HEAD and SHA256 for LLVM tools, CRT DLL,
SDK import library and native executables. Build/run logs and generated C are
retained there; `check-bounds.log` preserves the additional negative results.
The initial focused assertion PASS was captured in the execution session; a
subsequent bounds-only check replaced its original log. Native build/run logs
and the native artifact receipt were preserved unchanged.

Reproduction uses `scripts/check/tests/check-extern-census-windows.ps1`:
run `-Phase Prepare -EvidenceDir <new-private-directory>` once, then
`-Phase Check -EvidenceDir <same-directory>`. Tool/SDK/Bash paths are explicit
parameters. Check reuses native execution evidence rather than rebuilding.

The full-tree declaration extractor and census, ratchet baseline, unresolved
guard, and compiler qualification were not run. Sparse fixture inputs were not
used to bypass the census's 5,000-declaration gate. No general Windows symbol
guard or full bootstrap PASS is claimed.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `sh scripts/check/extern-backing-census.shs --selftest`: `PASS` (150 named PE exports + 8 target census fixtures, `exit 0`).
- Kept `verification_pending` per `blk_w4_extern_census_full_coff` (`todo:919`).

## 2026-12-18 Lane B Stage 2 Live Census Verification (`7778627fef16`)

- `sh scripts/check/extern-backing-census.shs --selftest`: `PASS` (`exit 0`).
- `sh scripts/check/extern-backing-census.shs --target x86_64-pc-windows-gnu`: `PASS` (5,120 definition sites, 2,589 `rt_*`, `0 c_source_target_excluded`, `45 target_excluded_not_actionable`, `exit 0`).
- `SIMPLE_BIN=<stage2_simple> sh scripts/check/extern-backing-census.shs` (`89ca5073a141`): `PASS` (`5295 TOTAL distinct extern symbols`: `2830 in_deployed_binary`, `989 GENUINELY_MISSING`, `414 interp_extern_registry`, `336 SHADOWED_BY_SPL_FN`, `319 c_runtime_source_only`, `293 DEAD_DECLARATION`, `47 rust_source_feature_gated`, `38 bare_exempt`, `27 external_library_symbol`, `2 windows_crt_export`, `exit 0`).
- Superseded by W3A/W3AB 2026-12-19 unstripped PE census + spec-pair closure below.

## 2026-12-19 W3A/W3AB Closure Verification

- `SIMPLE_BIN=simple_unstripped.exe` (SHA-256 `e417702f0099fffee35a54c36a405a1120dcbf42e69bad19d99c182e01146b90`, at `22b8113dd4ddacc01ceaccce039876822335e7b0`): `sh scripts/check/extern-backing-census.shs` `PASS` (`5325 TOTAL` distinct extern symbols, `1680 in_deployed_binary`, `exit 0`).
- `test/01_unit/scripts/windows_extern_census_repro_spec.spl` (`1/1 PASS`) & `test/01_unit/scripts/windows_extern_census_prevention_spec.spl` (`2/2 PASS`) on `dx_bootstrap` (`84a3d6579e0acfd7b412b7993f60fc8873661731`, SHA-256 `6df37eac93b5f219834dd5070cfe3b6a89ef5554ae8105c580acf7ce14485f33`).
