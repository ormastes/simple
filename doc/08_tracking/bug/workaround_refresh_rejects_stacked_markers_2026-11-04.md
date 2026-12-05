# Workaround refresh rejects two stacked `@workaround` markers

- id: workaround_refresh_rejects_stacked_markers_2026-11-04
- status: FIXED (2026-11-22)
- priority: P3
- found: 2026-11-04, phase-3 F3 lane (stage3 `s3_fable16` native-build of the test runner)

## Symptom

Every native-build over `src/lib` prints, non-fatally:

```
workarounds: refresh failed: build/scv/snapshots/<rev>/src/lib/common/serialization/__init__.spl:407: workaround must immediately precede the affected block
```

## Cause

`src/lib/common/serialization/__init__.spl:407-408` carries two consecutive
markers on `pub fn escape_string`:

```
# @workaround bug=methods_mir_2026-10-31 reason=...
# @workaround bug=rti007_any_return_rows_2026-11-01 reason=...
pub fn escape_string(value: text) -> text:
```

The refresh scanner requires the line after a marker to be code, so the first
of two stacked markers is rejected. The whole refresh then aborts, so no
workaround inventory is updated for the run.

## Expected

Either the scanner accepts a run of adjacent `@workaround` lines as all
applying to the next block, or the lint rejects stacking at authoring time.
A single bad marker should not abort the refresh of every other marker.

## Repro

`bin/simple native-build --entry <any> --source src/lib ...` and read stderr.

## 2026-11-04 update

`escape_string`, `structural_hash_text` and `hex_to_bytes` carried a stacked
`methods_mir_2026-10-31` marker ("untyped-param-recv") although each takes a
typed `value: text` parameter; those three markers were removed, leaving the
adjacent `rti007` marker, so the refresh no longer aborts. The scanner still
rejects any stacked pair (`src/app/bug/workaround_index.spl`: the affected line
may not start with `#`, and one marker carries one `bug=`), so this stays open.

## Root-Cause Fix & Verification (2026-11-22)

- `src/app/bug/workaround_index.spl` (`parse_workaround_source`, lines 146-152) advances `next` across any contiguous run of `workaround_marker_line(lines[next])` before checking that the shared target line is non-empty, non-comment code, binding every stacked `# @workaround` or `// @workaround` marker to the declaration line immediately below the stack while still rejecting trailing comments, blank lines, or EOF.
- Added explicit stacked-marker regression coverage (Simple `# @workaround`, C `// @workaround`, and negative trailing-comment/blank/EOF cases) in `test/01_unit/app/bug/workaround_stacked_markers_spec.spl`.

## Executed native regression (2026-11-30)

A Linux x86_64 standalone Simple executable imported the protected
`parse_workaround_source` implementation directly. Its build and execution
both exited 0 and all nine controls passed. Two stacks, using Simple `#`
and C `//` markers, each attached both IDs to the single following
declaration. The probe checked both source paths, marker lines 1 and 2
through `WorkaroundLineNumber.value`, and the reason and recovery metadata.
Seven detached-stack controls returned the expected diagnostic for intervening
line or block comments, blanks, and EOF with or without a final newline.

| Verified input or artifact | Identity |
| --- | --- |
| Protected source revision | `a379e6c4206086c47da39346ba1c6aed27c359f2` |
| Parser SHA-256 | `b672c11f7345bea05638abee122608772c601fcf50198b461b70090900f0101c` |
| Admitted Phase 1 compiler source | `7cfd4e7b6f11bab19a14992aeab65ff82c878871` |
| Phase 1 compiler SHA-256 | `aebe74742803efdca265b0a79815b14bb1806c37fa48e655a3e8b6f0f544dacf` |
| Hosted native-all runtime source | `802058520446f62279add12c9943692af7e20153` |
| `libsimple_native_all.a` SHA-256 | `8824d353febf06b6bc6373e45ee117d0f56d42717d7148a0fe0d922b800bdc9f` |
| Standalone probe source SHA-256 | `4864e524eda1e835425a9e034e0ea4873e04e651890ad9e4cd8e7f114c849ac1` |
| Native executable SHA-256 | `ee1259e7bef42c52257f4bc44405bcb4831ae02e665236869b1b334405032ab9` |
| Execution log SHA-256 | `aedb0ea7f449097dc7d4ea77137cb9179e53fef8726efc5aa1f3a2939b63192f` |

The target was `x86_64-unknown-linux-gnu` and the linker consumed the hosted
archive via `SIMPLE_RUNTIME_PATH`. The standalone run establishes the parser
behavior on that configuration. General CLI and SSpec execution remain
unverified by this run.
