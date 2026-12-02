# registry_generation_slot_spec

> Graph activation binds prepared and already-active generation parents to the exact selected slot under the common durable parent. These cases exercise real sibling directories, incorrect identities and an external store directory. They do not authorize garbage collection.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# registry_generation_slot_spec

Graph activation binds prepared and already-active generation parents to the exact selected slot under the common durable parent. These cases exercise real sibling directories, incorrect identities and an external store directory. They do not authorize garbage collection.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/simple_registry_package_distribution.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/registry_generation_slot_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Graph activation binds prepared and already-active generation parents to the exact selected slot under the common durable parent. These cases exercise real sibling directories, incorrect identities and an external store directory. They do not authorize garbage collection.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/simple_registry_package_distribution.md
**Research:** N/A

## Scenarios

### durable registry generation references

#### accepts the selected sibling but not a different package or profile slot

- Create real sibling package slots and a physical dependency payload marker
- Require the correct root and dependency slots; reject identity swaps
   - Expected: require_registry_generation_slot(root, root, root_selection).is_ok() is true
   - Expected: require_registry_generation_slot(root, target, dependency).is_ok() is true
   - Expected: require_registry_generation_slot(root + "/", target, dependency).is_err() is true
   - Expected: require_registry_generation_slot(root, target + "/", dependency).is_err() is true
   - Expected: require_registry_generation_slot(root, store + "//" + registry_generation_slot_key(dependency).unwrap(), dependency).is_err() is true
   - Expected: require_registry_generation_slot(root, root, dependency).is_err() is true
   - Expected: require_registry_generation_slot(root, target, debug).is_err() is true
   - Expected: require_registry_generation_slot(root, target, update).is_ok() is true
   - Expected: read_file_text_result(target + "/payload.marker").unwrap() equals `retained dependency bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create real sibling package slots and a physical dependency payload marker")
val store = slot_fixture_directory()
val root_selection = slot_fixture_selection("@fixture/root", "release", "1.0.0")
val dependency = slot_fixture_selection("@fixture/dep", "release", "1.0.0")
val root = store + "/" + registry_generation_slot_key(root_selection).unwrap()
val target = store + "/" + registry_generation_slot_key(dependency).unwrap()
assert(dir_create_all(root))
assert(dir_create_all(target))
assert(file_write(target + "/payload.marker", "retained dependency bytes"))
step("Require the correct root and dependency slots; reject identity swaps")
expect(require_registry_generation_slot(root, root, root_selection).is_ok()).to_equal(true)
expect(require_registry_generation_slot(root, target, dependency).is_ok()).to_equal(true)
expect(require_registry_generation_slot(root + "/", target, dependency).is_err()).to_equal(true)
expect(require_registry_generation_slot(root, target + "/", dependency).is_err()).to_equal(true)
expect(require_registry_generation_slot(root, store + "//" + registry_generation_slot_key(dependency).unwrap(), dependency).is_err()).to_equal(true)
expect(require_registry_generation_slot(root, root, dependency).is_err()).to_equal(true)
val debug = slot_fixture_selection("@fixture/dep", "debug", "1.0.0")
expect(require_registry_generation_slot(root, target, debug).is_err()).to_equal(true)
val update = slot_fixture_selection("@fixture/dep", "release", "2.0.0")
expect(require_registry_generation_slot(root, target, update).is_ok()).to_equal(true)
expect(read_file_text_result(target + "/payload.marker").unwrap()).to_equal("retained dependency bytes")
```

</details>

#### refuses a matching key under another store and a missing sibling without mutation

- Create separate real stores with the same selected digest basename
- Reject foreign and unavailable parents; leave foreign bytes untouched
   - Expected: require_registry_generation_slot(root, foreign, dependency).is_err() is true
   - Expected: require_registry_generation_slot(root, store + "/" + key, dependency).is_err() is true
   - Expected: read_file_text_result(foreign + "/payload.marker").unwrap() equals `foreign bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create separate real stores with the same selected digest basename")
val store = slot_fixture_directory()
val other = slot_fixture_directory()
val selection = slot_fixture_selection("@fixture/root", "release", "1.0.0")
val dependency = slot_fixture_selection("@fixture/dep", "release", "1.0.0")
val root = store + "/" + registry_generation_slot_key(selection).unwrap()
val key = registry_generation_slot_key(dependency).unwrap()
val foreign = other + "/" + key
assert(dir_create_all(root))
assert(dir_create_all(foreign))
assert(file_write(foreign + "/payload.marker", "foreign bytes"))
step("Reject foreign and unavailable parents; leave foreign bytes untouched")
expect(require_registry_generation_slot(root, foreign, dependency).is_err()).to_equal(true)
expect(require_registry_generation_slot(root, store + "/" + key, dependency).is_err()).to_equal(true)
expect(read_file_text_result(foreign + "/payload.marker").unwrap()).to_equal("foreign bytes")
```

</details>

### no-follow slot ownership on POSIX

#### rejects a symlink to a real directory even when the caller appends a slash

- Create a real root slot and a selected-name symlink to a foreign payload
- Refuse both direct and trailing-slash link spellings without mutation
   - Expected: require_registry_generation_slot(root, target, dependency).is_err() is true
   - Expected: require_registry_generation_slot(root, target + "/", dependency).is_err() is true
   - Expected: require_registry_generation_slot(target + "/", root, root_selection).is_err() is true
   - Expected: read_file_text_result(foreign + "/payload.marker").unwrap() equals `foreign bytes`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a real root slot and a selected-name symlink to a foreign payload")
val store = slot_fixture_directory()
val foreign = slot_fixture_directory()
val root_selection = slot_fixture_selection("@fixture/root", "release", "1.0.0")
val dependency = slot_fixture_selection("@fixture/dep", "release", "1.0.0")
val root = store + "/" + registry_generation_slot_key(root_selection).unwrap()
val target = store + "/" + registry_generation_slot_key(dependency).unwrap()
assert(dir_create_all(root))
assert(file_write(foreign + "/payload.marker", "foreign bytes"))
assert(create_symlink(foreign, target))
step("Refuse both direct and trailing-slash link spellings without mutation")
expect(require_registry_generation_slot(root, target, dependency).is_err()).to_equal(true)
expect(require_registry_generation_slot(root, target + "/", dependency).is_err()).to_equal(true)
expect(require_registry_generation_slot(target + "/", root, root_selection).is_err()).to_equal(true)
expect(read_file_text_result(foreign + "/payload.marker").unwrap()).to_equal("foreign bytes")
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


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/simple_registry_package_distribution.md`


</details>
