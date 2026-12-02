# Add Transaction Specification

> Tests covering canonical package add transaction, Windows package update journal path, POSIX package update journal path.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Add Transaction Specification

## Scenarios

### canonical package add transaction

#### refuses invalid aliases and unsupported registry selectors without changing manifest or lock

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = add_transaction_fixture()
val original = "# retained comment\nname: consumer\nversion: 1.0.0\n"
assert(file_write(root + "/package.sdn", original))
for name in ["../outside", "example@1.0.0", "@alice/example"]:
    expect(do_add(root, name, "", "", "", root + "/source", false)).to_equal(1)
    expect(read_file_text_result(root + "/package.sdn").unwrap()).to_equal(original)
expect(file_exists(root + "/package.lock.sdn")).to_be(false)
expect(file_exists(root + "/packages")).to_be(false)
```

</details>

#### restores exact original manifest bytes when real dependency resolution fails

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = add_transaction_fixture()
val original = "# retained original\r\nname: consumer\r\nversion: 1.0.0\r\n"
assert(file_write(root + "/package.sdn", original))
expect(do_add(root, "example", "", "", "", root + "/missing-source", false)).to_equal(1)
expect(read_file_text_result(root + "/package.sdn").unwrap()).to_equal(original)
expect(file_exists(root + "/package.lock.sdn")).to_be(false)
```

</details>

#### uses legacy nested project SDN and installs real source bytes through the same core

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = add_transaction_fixture()
val original = "# legacy manifest\nproject:\n    name: consumer\n    dependencies:\n# keep tail\ncustom: kept\n"
assert(file_write(root + "/simple.sdn", original))
val layout = PackageInstallLayout(manifest_path: root + "/simple.sdn",
    lock_path: root + "/package.lock.sdn", view_path: root + "/simple_modules")
val request = package_add_request("example", "", "", "", root + "/source", false).unwrap()
expect(add_package_layout(layout, request, true).is_ok()).to_be(true)
expect(read_file_text_result(root + "/simple_modules/example/src/payload.spl").unwrap()).to_equal("# actual package bytes\n")

val updated = read_file_text_result(root + "/simple.sdn").unwrap()
expect(updated).to_start_with("# legacy manifest\nproject:\n    name: consumer\n    dependencies:\n")
expect(updated).to_end_with("# keep tail\ncustom: kept\n")
expect(parse_manifest(updated, true).unwrap().find_dep("example").unwrap().path).to_equal(root + "/source")
expect(parse_lock_file(root + "/package.lock.sdn").unwrap().unwrap().find_entry("example").unwrap().source_type).to_equal("path")
```

</details>

#### clears only the proven fresh alias after an existing-view conflict and permits a corrected retry

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val root = add_transaction_fixture()
val original = "# retain existing dependency\nname: consumer\nversion: 1.0.0\ndependencies:\n    zzz-blocked: {{path: \"{root}/source\"}}\n"
assert(file_write(root + "/package.sdn", original))
assert(dir_create_all(root + "/packages"))
assert(file_write(root + "/packages/zzz-blocked", "foreign alias sentinel"))
expect(do_add(root, "aaa-new", "", "", "", root + "/source", false)).to_equal(1)
expect(read_file_text_result(root + "/package.sdn").unwrap()).to_equal(original)
expect(read_file_text_result(root + "/packages/zzz-blocked").unwrap()).to_equal("foreign alias sentinel")
expect(path_entry_present(root + "/packages/aaa-new").unwrap()).to_be(false)
expect(file_exists(root + "/package.lock.sdn")).to_be(false)
# The fixture owner explicitly removes its own foreign blocker; retry
# must succeed without manually repairing an orphaned new alias.
assert(file_delete(root + "/packages/zzz-blocked"))
expect(do_add(root, "aaa-new", "", "", "", root + "/source", false)).to_equal(0)
expect(read_file_text_result(root + "/packages/aaa-new/src/payload.spl").unwrap()).to_equal("# actual package bytes\n")
expect(parse_lock_file(root + "/package.lock.sdn").unwrap().unwrap().find_entry("aaa-new").unwrap().source_type).to_equal("path")
```

</details>

#### preserves the manifest lock and active view while an interrupted Git journal awaits recovery

- Install a real local package before the interrupted update
   - Expected: do_add(root, "example", "", "", "", root + "/source", false) equals `0`
- Refuse each ordinary workspace mutation and keep dry run read-only
   - Expected: do_install(root, false, false, true) equals `1`
   - Expected: do_add(root, "next", "", "", "", root + "/source", false) equals `1`
   - Expected: do_remove(root, "example", false) equals `1`
   - Expected: do_install(root, false, true, true) equals `0`
- Check the exact durable workspace witness is untouched
   - Expected: read_file_text_result(root + "/package.sdn").unwrap() equals `manifest`
   - Expected: read_file_text_result(root + "/package.lock.sdn").unwrap() equals `lock`
   - Expected: read_file_text_result(root + "/packages/example/src/payload.spl").unwrap() equals `payload`
   - Expected: read_file_text_result(journal).unwrap() equals `interrupted journal; preserve these bytes`
   - Expected: path_entry_present(root + "/packages/next").unwrap() is false
- Remove the fixture's journal and repeat the existing install
   - Expected: do_install(root, false, false, true) equals `0`
   - Expected: read_file_text_result(root + "/packages/example/src/payload.spl").unwrap() equals `payload`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Install a real local package before the interrupted update")
val root = add_transaction_fixture()
assert(file_write(root + "/package.sdn", "name: consumer\nversion: 1.0.0\n"))
expect(do_add(root, "example", "", "", "", root + "/source", false)).to_equal(0)
val manifest = read_file_text_result(root + "/package.sdn").unwrap()
val lock = read_file_text_result(root + "/package.lock.sdn").unwrap()
val payload = read_file_text_result(root + "/packages/example/src/payload.spl").unwrap()
val journal = root + "/" + GIT_UPDATE_JOURNAL
assert(file_write(journal, "interrupted journal; preserve these bytes"))

step("Refuse each ordinary workspace mutation and keep dry run read-only")
expect(do_install(root, false, false, true)).to_equal(1)
expect(do_add(root, "next", "", "", "", root + "/source", false)).to_equal(1)
expect(do_remove(root, "example", false)).to_equal(1)
expect(do_install(root, false, true, true)).to_equal(0)

step("Check the exact durable workspace witness is untouched")
expect(read_file_text_result(root + "/package.sdn").unwrap()).to_equal(manifest)
expect(read_file_text_result(root + "/package.lock.sdn").unwrap()).to_equal(lock)
expect(read_file_text_result(root + "/packages/example/src/payload.spl").unwrap()).to_equal(payload)
expect(read_file_text_result(journal).unwrap()).to_equal("interrupted journal; preserve these bytes")
expect(path_entry_present(root + "/packages/next").unwrap()).to_equal(false)

step("Remove the fixture's journal and repeat the existing install")
# This test owns the intentionally malformed marker. Recovery of a
# valid interrupted Git transaction is exercised in the Git journal spec.
assert(file_delete(journal))
expect(do_install(root, false, false, true)).to_equal(0)
expect(read_file_text_result(root + "/packages/example/src/payload.spl").unwrap()).to_equal(payload)
```

</details>

#### shares the pending journal guard with the legacy simple.sdn layout

- Place an interrupted journal next to the shared workspace lock
- Refuse install and add without creating a second view or lock
   - Expected: install_package_layout(layout, false, false, true, true).is_err() is true
   - Expected: add_package_layout(layout, request, true).is_err() is true
   - Expected: read_file_text_result(root + "/simple.sdn").unwrap() equals `original`
   - Expected: read_file_text_result(root + "/" + GIT_UPDATE_JOURNAL).unwrap() equals `preserved journal`
   - Expected: path_entry_present(root + "/package.lock.sdn").unwrap() is false
   - Expected: path_entry_present(root + "/simple_modules").unwrap() is false
- Resolve the relative layout and retry after fixture cleanup
   - Expected: add_package_layout(layout, request, true).is_ok() is true
   - Expected: read_file_text_result(root + "/simple_modules/example/src/payload.spl").unwrap() equals `# actual package bytes\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Place an interrupted journal next to the shared workspace lock")
val root = add_transaction_fixture()
val original = "project:\n    name: consumer\n    dependencies:\n"
assert(file_write(root + "/simple.sdn", original))
assert(file_write(root + "/" + GIT_UPDATE_JOURNAL, "preserved journal"))
val relative = "build/test-artifacts/pkg-add/" + path_basename(root)
val layout = PackageInstallLayout(manifest_path: relative + "/simple.sdn",
    lock_path: relative + "/package.lock.sdn", view_path: relative + "/simple_modules")
val request = package_add_request("example", "", "", "", root + "/source", false).unwrap()

step("Refuse install and add without creating a second view or lock")
expect(install_package_layout(layout, false, false, true, true).is_err()).to_equal(true)
expect(add_package_layout(layout, request, true).is_err()).to_equal(true)
expect(read_file_text_result(root + "/simple.sdn").unwrap()).to_equal(original)
expect(read_file_text_result(root + "/" + GIT_UPDATE_JOURNAL).unwrap()).to_equal("preserved journal")
expect(path_entry_present(root + "/package.lock.sdn").unwrap()).to_equal(false)
expect(path_entry_present(root + "/simple_modules").unwrap()).to_equal(false)

step("Resolve the relative layout and retry after fixture cleanup")
assert(file_delete(root + "/" + GIT_UPDATE_JOURNAL))
expect(add_package_layout(layout, request, true).is_ok()).to_equal(true)
expect(read_file_text_result(root + "/simple_modules/example/src/payload.spl").unwrap()).to_equal("# actual package bytes\n")
```

</details>

### Windows package update journal path

#### checks a native backslash lock path in its own directory before mutation

- Place an interrupted journal in an isolated workspace distinct from the current directory
- Refuse writes using the native lock spelling and retain the actual workspace
   - Expected: install_package_layout(layout, false, false, true, true).is_err() is true
   - Expected: add_package_layout(layout, request, true).is_err() is true
   - Expected: read_file_text_result(root + "/package.sdn").unwrap() equals `original`
   - Expected: read_file_text_result(journal).unwrap() equals `preserve native workspace journal`
   - Expected: path_entry_present(root + "/package.lock.sdn").unwrap() is false
   - Expected: path_entry_present(root + "/packages").unwrap() is false
- Remove only the fixture journal and install from the same native lock path
   - Expected: add_package_layout(layout, request, true).is_ok() is true
   - Expected: read_file_text_result(root + "/packages/example/src/payload.spl").unwrap() equals `# actual package bytes\n`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Place an interrupted journal in an isolated workspace distinct from the current directory")
val root = add_transaction_fixture()
val original = "name: consumer\nversion: 1.0.0\n"
assert(file_write(root + "/package.sdn", original))
val journal = root + "/" + GIT_UPDATE_JOURNAL
assert(file_write(journal, "preserve native workspace journal"))
val native_lock = (root + "/package.lock.sdn").replace("/", "\\")
val layout = PackageInstallLayout(manifest_path: root + "/package.sdn",
    lock_path: native_lock, view_path: root + "/packages")
val request = package_add_request("example", "", "", "", root + "/source", false).unwrap()

step("Refuse writes using the native lock spelling and retain the actual workspace")
expect(require_no_pending_git_update(native_lock).unwrap_err()).to_contain("Pending Git update journal")
expect(install_package_layout(layout, false, false, true, true).is_err()).to_equal(true)
expect(add_package_layout(layout, request, true).is_err()).to_equal(true)
expect(read_file_text_result(root + "/package.sdn").unwrap()).to_equal(original)
expect(read_file_text_result(journal).unwrap()).to_equal("preserve native workspace journal")
expect(path_entry_present(root + "/package.lock.sdn").unwrap()).to_equal(false)
expect(path_entry_present(root + "/packages").unwrap()).to_equal(false)

step("Remove only the fixture journal and install from the same native lock path")
assert(file_delete(journal))
expect(add_package_layout(layout, request, true).is_ok()).to_equal(true)
expect(read_file_text_result(root + "/packages/example/src/payload.spl").unwrap()).to_equal("# actual package bytes\n")
```

</details>

### POSIX package update journal path

#### preserves a literal backslash in the physical lock parent name

- Create distinct literal and separator-shaped directories
- Refuse only the lock beside the literal-name journal
   - Expected: require_no_pending_git_update(separate + "/package.lock.sdn").is_ok() is true
   - Expected: read_file_text_result(journal).unwrap() equals `literal backslash journal`
   - Expected: path_entry_present(separate + "/" + GIT_UPDATE_JOURNAL).unwrap() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create distinct literal and separator-shaped directories")
val root = add_transaction_fixture()
val literal = root + "/name\\part"
val separate = root + "/name/part"
assert(dir_create_all(literal))
assert(dir_create_all(separate))
val journal = literal + "/" + GIT_UPDATE_JOURNAL
assert(file_write(journal, "literal backslash journal"))

step("Refuse only the lock beside the literal-name journal")
expect(require_no_pending_git_update(literal + "/package.lock.sdn").unwrap_err()).to_contain("Pending Git update journal")
expect(require_no_pending_git_update(separate + "/package.lock.sdn").is_ok()).to_equal(true)
expect(read_file_text_result(journal).unwrap()).to_equal("literal backslash journal")
expect(path_entry_present(separate + "/" + GIT_UPDATE_JOURNAL).unwrap()).to_equal(false)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/pkg/add_transaction_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering canonical package add transaction, Windows package update journal path, POSIX package update journal path.
- canonical package add transaction
- Windows package update journal path
- POSIX package update journal path

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
