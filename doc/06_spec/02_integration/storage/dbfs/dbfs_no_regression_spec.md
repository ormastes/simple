# dbfs_no_regression_spec

> DBFS Hosted Seam Specification

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# dbfs_no_regression_spec

DBFS Hosted Seam Specification

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/02_integration/storage/dbfs/dbfs_no_regression_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

DBFS Hosted Seam Specification

Runs the same hosted mount-table contract as FAT32 so DBFS stays compatible
with shared filesystem regression coverage.

## Scenarios

The canonical mount root is a directory. A trailing slash on a non-root path returns InvalidArg. Each file case checks the initial miss before creating and reopening the empty file.

### DBFS hosted seam — mount and stat

#### DBFS volume mounts without error

<details>
<summary>Executable SSpec</summary>

```simple
val mt = make_dbfs_mounted()
assert_mount_root_is_dir(mt, "/data")
```

</details>

#### stat accepts the canonical DBFS root and rejects a trailing slash

<details>
<summary>Executable SSpec</summary>

```simple
val mt = make_dbfs_mounted()
assert_mount_root_spelling(mt, "/data")
```

</details>

### DBFS hosted seam — readdir and open

#### a fresh DBFS root has no directory entries

<details>
<summary>Executable SSpec</summary>

```simple
val mt = make_dbfs_mounted()
assert_empty_mount_root(mt, "/data")
```

</details>

#### open on a DBFS path returns a valid handle

<details>
<summary>Executable SSpec</summary>

```simple
var mt = create_empty_readme(make_dbfs_mounted(), "/data/README.TXT")
val handle = mt.open("/data/README.TXT", OpenFlags.read_only()).unwrap()
expect(handle.id > 0).to_equal(true)
mt.close(handle).unwrap()
```

</details>

#### read on DBFS returns empty content rather than erroring

<details>
<summary>Executable SSpec</summary>

```simple
var mt = create_empty_readme(make_dbfs_mounted(), "/data/README.TXT")
val handle = mt.open("/data/README.TXT", OpenFlags.read_only()).unwrap()
expect(mt.read(handle, 13).unwrap()).to_equal("")
mt.close(handle).unwrap()
```

</details>

#### opens real DBFS bytes for execution without creating misses

<details>
<summary>Executable SSpec</summary>

```simple
var table = make_dbfs_mounted()
val created = table.open("/data/program.smf", OpenFlags.create_write()).unwrap()
table.write(created, "SMF1").unwrap()
table.close(created).unwrap()
expect(table.stat("/data/program.smf").unwrap().size).to_equal(4)
val binding = table.open_for_execute("/data/program.smf", ExecuteTrust.Trusted).unwrap()
expect(binding.backend_name).to_equal("DbFsDriver")
expect(binding.size).to_equal(4)
expect(table.execute_binding_is_current(binding)).to_equal(true)
expect(table.pread(binding.file_handle, 0, binding.size).unwrap()).to_equal("SMF1")
table.close(binding.file_handle).unwrap()
expect(table.open_for_execute("/data/missing.smf", ExecuteTrust.Trusted).is_err()).to_equal(true)
expect(table.stat("/data/missing.smf").is_err()).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-INTEGRATION`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

The historical generation receipt below predates the hosted fixture update.

- Canonical SPipe generation for source `69a35f38382f334e1b4d9f568807b6620a38572d8ff22d897ca38148a47aa81d`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `69a35f38382f334e1b4d9f568807b6620a38572d8ff22d897ca38148a47aa81d`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `69a35f38382f334e1b4d9f568807b6620a38572d8ff22d897ca38148a47aa81d`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **82/100**; effective score: **49/100**; blockers: **1**.

SSpec documentization score: 49/100
source: test/02_integration/storage/dbfs/dbfs_no_regression_spec.spl
mirror: doc/06_spec/02_integration/storage/dbfs/dbfs_no_regression_spec.md (current)
findings: 6 blockers: 1
  narrative=100 structure=100 oracle=50
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
  raw=82; blocker cap makes effective=49
doc/06_spec/02_integration/storage/dbfs/dbfs_no_regression_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/02_integration/storage/dbfs/dbfs_no_regression_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
test/02_integration/storage/dbfs/dbfs_no_regression_spec.spl:1:1: blocker SSDOC-ORA-001 [oracle] (-50): no real executed assertion or compiler oracle
  why: A passing-looking document without an oracle is not conformance evidence.
  improve: Replace placeholders with an observable production assertion.
test/02_integration/storage/dbfs/dbfs_no_regression_spec.spl:38:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'DBFS volume mounts without error' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/02_integration/storage/dbfs/dbfs_no_regression_spec.spl:44:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'stat on DBFS root returns is_dir=true' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/02_integration/storage/dbfs/dbfs_no_regression_spec.spl:51:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'readdir on DBFS root returns a stable empty-or-better listing' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->
