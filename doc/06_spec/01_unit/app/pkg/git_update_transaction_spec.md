# git_update_transaction_spec

> Linux filesystem qualification is pending an admitted runtime. This scenario inventory is not an execution receipt.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# git_update_transaction_spec

Linux filesystem qualification is pending an admitted runtime. This scenario inventory is not an execution receipt.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/agent_tasks/simple_registry_package_distribution.md |
| Design | doc/05_design/infra/package_git_update_transaction_v1.md |
| Research | N/A |
| Source | `test/01_unit/app/pkg/git_update_transaction_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Linux filesystem qualification is pending an admitted runtime. This scenario inventory is not an execution receipt.

## Examples

Run the focused scenario file with the admitted Linux FullCLI and `--mode=interpreter --assert-ran`.

**Requirements:** N/A
**Plan:** doc/03_plan/agent_tasks/simple_registry_package_distribution.md
**Design:** doc/05_design/infra/package_git_update_transaction_v1.md
**Research:** N/A

## Scenarios

### Git workspace update journal

#### selects old or new exclusively from the exact durable lock digest

- Encode and decode the canonical Git update journal
- Select recovery using the exact old or new lock digest
   - Expected: _git_update_recovery_decision(journal, fixture.old_lock_sha256).unwrap() equals `GitUpdateRecoveryResult.RestoredOldView`
   - Expected: _git_update_recovery_decision(journal, fixture.new_lock_sha256).unwrap() equals `GitUpdateRecoveryResult.CompletedNewView`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Encode and decode the canonical Git update journal")
val fixture = _txn_vector()
val journal = _git_update_decode_journal(_git_update_encode_journal(fixture)).unwrap()
step("Select recovery using the exact old or new lock digest")
expect(_git_update_recovery_decision(journal, fixture.old_lock_sha256).unwrap()).to_equal(GitUpdateRecoveryResult.RestoredOldView)
expect(_git_update_recovery_decision(journal, fixture.new_lock_sha256).unwrap()).to_equal(GitUpdateRecoveryResult.CompletedNewView)
expect(_git_update_recovery_decision(journal, fixture.old_commit).is_err()).to_be(true)
```

</details>

#### rejects traversal aliases, equal digests and non-canonical content

- Reject a traversal alias, an ambiguous digest pair, and changed journal bytes


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject a traversal alias, an ambiguous digest pair, and changed journal bytes")
var fixture = _txn_vector()
fixture.alias = "../demo"
expect(_git_update_decode_journal(_git_update_encode_journal(fixture)).is_err()).to_be(true)
fixture = _txn_vector()
fixture.new_lock_sha256 = fixture.old_lock_sha256
expect(_git_update_decode_journal(_git_update_encode_journal(fixture)).is_err()).to_be(true)
var bytes = _git_update_encode_journal(_txn_vector())
bytes.push(10u8)
expect(_git_update_decode_journal(bytes).is_err()).to_be(true)
```

</details>

### Git workspace update interrupted on disk

#### requires exact real workspace and package directory spelling before synchronization

- Prepare an isolated real workspace and package directory
- Accept the exact physical workspace and refuse alternate path spelling


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Prepare an isolated real workspace and package directory")
val raw = secure_temp_dir("/tmp", ".simple-git-sync-fixture-").unwrap()
val project = file_canonicalize(raw) ?? ""
expect(project == "").to_be(false)
expect(dir_create_all(project + "/packages")).to_be(true)
step("Accept the exact physical workspace and refuse alternate path spelling")
expect(_git_update_require_sync(project).is_ok()).to_be(true)
expect(_git_update_require_sync(project + "/").is_err()).to_be(true)
expect(_git_update_require_sync(project + "/.").is_err()).to_be(true)
expect(path_entry_present(project + "/" + GIT_UPDATE_JOURNAL).unwrap()).to_be(false)
```

</details>

#### restores old or committed views against real Git clones without rewriting lock bytes

- Create real Git clones for interrupted workspace recovery
- Refuse alternate workspace spelling and retain both view and journal before recovery
- Recover an interrupted view using the exact old lock or committed new lock
- Refuse conflicting witness bytes and preserve the physical journal


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create real Git clones for interrupted workspace recovery")
step("Refuse alternate workspace spelling and retain both view and journal before recovery")
step("Recover an interrupted view using the exact old lock or committed new lock")
step("Refuse conflicting witness bytes and preserve the physical journal")
match _txn_exercise_interrupted_swap():
    case Ok(_): ()
    case Err(reason): panic(reason)
```

</details>

#### makes empty recovery a no-op and refuses malformed journals without changing witnesses

- Invoke the recovery command on an empty workspace and with an unknown option
- Attempt recovery of a malformed journal and preserve exact bytes and view absence


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke the recovery command on an empty workspace and with an unknown option")
step("Attempt recovery of a malformed journal and preserve exact bytes and view absence")
match _txn_exercise_recovery_noop_and_malformed():
    case Ok(_): ()
    case Err(reason): panic(reason)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/agent_tasks/simple_registry_package_distribution.md`
- **Design:** `doc/05_design/infra/package_git_update_transaction_v1.md`


</details>
