# SCV Compile Snapshot Foreign Staging Recovery Prevention

> Verifies that `scv_compile_snapshot_recover_v1` and `scv_compile_snapshot_acquire_v2`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SCV Compile Snapshot Foreign Staging Recovery Prevention

Verifies that `scv_compile_snapshot_recover_v1` and `scv_compile_snapshot_acquire_v2`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/scv/compile_snapshot_foreign_staging_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Verifies that `scv_compile_snapshot_recover_v1` and `scv_compile_snapshot_acquire_v2`
probe `.tmp.<pid>.*` staging directory owners with arbitrary-PID `process_exists(owner_pid)`
rather than owned-children-only `process_is_running`, so live foreign-owner staging
directories are never deleted mid-publish while abandoned dead-PID staging directories
are cleanly reaped.

## Scenarios

### SCV compile snapshot foreign staging preservation

#### preserves live foreign-PID staging while reaping dead-PID staging in recover_v1

- Create cache staging dirs for dead, self, and live foreign PIDs
   - Expected: foreign_pid > 0 is true
   - Expected: foreign_pid != self_pid is true
   - Expected: dead_pid > 0 is true
   - Expected: dir_create(dead_tmp, true) is true
   - Expected: dir_create(self_tmp, true) is true
   - Expected: dir_create(foreign_tmp, true) is true
   - Expected: file_write("{dead_tmp}/partial", "abandoned") is true
   - Expected: file_write("{foreign_tmp}/partial", "foreign-live") is true
- Run scv_compile_snapshot_recover_v1 and confirm only dead staging is removed
   - Expected: removed equals `1`
   - Expected: dir_exists(dead_tmp) is false
   - Expected: dir_exists(self_tmp) is true
   - Expected: dir_exists(foreign_tmp) is true
   - Expected: file_read("{foreign_tmp}/partial") equals `foreign-live`
- Confirm repeat recovery is idempotent and leaves live foreign staging intact
   - Expected: scv_compile_snapshot_recover_v1(cache) equals `0`
   - Expected: dir_exists(foreign_tmp) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create cache staging dirs for dead, self, and live foreign PIDs")
val self_pid = getpid()
val foreign_pid = _scv_foreign_live_pid()
val dead_pid = _scv_dead_pid()
expect(foreign_pid > 0).to_equal(true)
expect(foreign_pid != self_pid).to_equal(true)
expect(dead_pid > 0).to_equal(true)

val root = path_absolute("build/test-artifacts/scv-foreign-recover-{self_pid}").replace("\\", "/")
dir_remove(root, true)
val cache = root + "/build/scv"
val dead_tmp = "{cache}/snapshots/.tmp.{dead_pid}.abandoned"
val self_tmp = "{cache}/snapshots/.tmp.{self_pid}.self"
val foreign_tmp = "{cache}/snapshots/.tmp.{foreign_pid}.foreign"
expect(dir_create(dead_tmp, true)).to_equal(true)
expect(dir_create(self_tmp, true)).to_equal(true)
expect(dir_create(foreign_tmp, true)).to_equal(true)
expect(file_write("{dead_tmp}/partial", "abandoned")).to_equal(true)
expect(file_write("{foreign_tmp}/partial", "foreign-live")).to_equal(true)

step("Run scv_compile_snapshot_recover_v1 and confirm only dead staging is removed")
val removed = scv_compile_snapshot_recover_v1(cache)
expect(removed).to_equal(1)
expect(dir_exists(dead_tmp)).to_equal(false)
expect(dir_exists(self_tmp)).to_equal(true)
expect(dir_exists(foreign_tmp)).to_equal(true)
expect(file_read("{foreign_tmp}/partial")).to_equal("foreign-live")

step("Confirm repeat recovery is idempotent and leaves live foreign staging intact")
expect(scv_compile_snapshot_recover_v1(cache)).to_equal(0)
expect(dir_exists(foreign_tmp)).to_equal(true)
dir_remove(root, true)
```

</details>

#### preserves live foreign-PID staging during scv_compile_snapshot_acquire_v2

- Publish initial SCV source inventory and seed foreign + dead staging dirs
   - Expected: foreign_pid > 0 is true
   - Expected: dead_pid > 0 is true
   - Expected: dir_create(root + "/src", true) is true
   - Expected: file_write_bytes(root + "/src/main.spl", text_to_utf8_bytes(src_content)) is true
   - Expected: dir_create(dead_tmp, true) is true
   - Expected: dir_create(foreign_tmp, true) is true
   - Expected: file_write("{dead_tmp}/SCV_COMPILE_SNAPSHOT", "stale") is true
   - Expected: file_write("{foreign_tmp}/SCV_COMPILE_SNAPSHOT", "live-foreign") is true
- Acquire snapshot and verify dead staging was reaped while foreign staging stayed
   - Expected: acquired.valid is true
   - Expected: dir_exists(dead_tmp) is false
   - Expected: dir_exists(foreign_tmp) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Publish initial SCV source inventory and seed foreign + dead staging dirs")
val self_pid = getpid()
val foreign_pid = _scv_foreign_live_pid()
val dead_pid = _scv_dead_pid()
expect(foreign_pid > 0).to_equal(true)
expect(dead_pid > 0).to_equal(true)

val root = path_absolute("build/test-artifacts/scv-foreign-acquire-{self_pid}").replace("\\", "/")
dir_remove(root, true)
val cache = root + "/build/scv"
val src_content = "fn foreign_probe() -> i64:\n    11\n"
expect(dir_create(root + "/src", true)).to_equal(true)
expect(file_write_bytes(root + "/src/main.spl", text_to_utf8_bytes(src_content))).to_equal(true)
expect(compile_source_inventory_apply_and_publish_v1(cache,
    [compile_source_inventory_filesystem_event_v1("create", "src/main.spl", src_content)]).valid).to_equal(true)

val dead_tmp = "{cache}/snapshots/.tmp.{dead_pid}.stale"
val foreign_tmp = "{cache}/snapshots/.tmp.{foreign_pid}.concurrent"
expect(dir_create(dead_tmp, true)).to_equal(true)
expect(dir_create(foreign_tmp, true)).to_equal(true)
expect(file_write("{dead_tmp}/SCV_COMPILE_SNAPSHOT", "stale")).to_equal(true)
expect(file_write("{foreign_tmp}/SCV_COMPILE_SNAPSHOT", "live-foreign")).to_equal(true)

step("Acquire snapshot and verify dead staging was reaped while foreign staging stayed")
val acquired = scv_compile_snapshot_acquire_v2(root, cache, ["src"])
expect(acquired.valid).to_equal(true)
expect(dir_exists(dead_tmp)).to_equal(false)
expect(dir_exists(foreign_tmp)).to_equal(true)
dir_remove(root, true)
```

</details>

#### uses arbitrary-PID process_exists instead of process_is_running in recover_v1

- Verify compile_snapshot_retention_v1.spl imports and calls process_exists
   - Expected: src does not contain `process_is_running`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify compile_snapshot_retention_v1.spl imports and calls process_exists")
val src = file_read("src/compiler/80.driver/scv/compile_snapshot_retention_v1.spl")
expect(src).to_contain("not process_exists(owner_pid)")
expect(src.contains("process_is_running")).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
