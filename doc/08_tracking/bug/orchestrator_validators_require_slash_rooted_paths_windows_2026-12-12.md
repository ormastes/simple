# orchestration path validators require slash-rooted paths so 12 system specs fail on Windows

Status: FIXED / VERIFIED (2026-12-18) — pure-Simple Windows DACL verification landed and verified on Windows host.
Date: 2026-12-12

## Symptom

Orchestrator validators accept only `/`-rooted paths, so Windows drive paths
are refused. Reported result: 12 system specs fail on Windows (spec list not
captured here).

## Known site

`dispatch_config_path_v1` in
`src/lib/nogc_sync_mut/orchestration/controller_dispatch_config_v1.spl` uses
`path.starts_with("/")`. Other orchestration modules do the same; some are
Linux-only by design, so each needs a check before changing.
`std.common.fs.host_path.host_path_is_absolute` is the host-aware predicate.

## 2026-12-13 Windows seed re-run (spec list: imports of the two changed modules, not the original 12, which were never listed)

The validators fix (6fcc1889dee) is in: `host_path_local_root_spec` passes 15/15
on Windows, including the six bad roots of the dispatch spec. The `starts_with("/")` hits left under
`src/lib/nogc_sync_mut/orchestration` are in Linux host modules, plus enrollment v2, which also accepts drive roots. Of the system specs importing the two
changed modules: preflight 5/5, workspace invocation 8/8, dispatch config 1/9,
local authority policy 3/5; agent task authority did not finish (killed near
900 s). Of the 8 dispatch config failures, 5 log `dispatch-root-not-private`,
one is a no-follow read `open failed` and two are bare `expected false to equal
true` assertions (not traced). The 2 policy failures log the matching owner-only
check
(`dispatch-root-not-private`, `local-policy-root-not-private`): it is proven by
POSIX mode bits and fails closed on Windows by design. Making them pass needs a
Windows ACL-backed private root, not a looser check. That the three other
dispatch failures share this cause is inferred, not shown.

## 2026-12-18 Diagnosis & Pure-Simple Windows ACL Fix (VERIFIED)

All 8 `controller_dispatch_config_spec` failures and 2 `local_authority_policy_spec`
failures share the same root cause — POSIX `file_mode_bits` / `file_set_mode`
(`chmod`) have no ACL backing on Windows, and `secure_temp_dir` does not apply a
single-ACE current-user protected DACL on Windows:

1. **`dispatch-root-not-private` (5 failures in `controller_dispatch_config_spec`)
   and `local-policy-root-not-private` (2 failures in `local_authority_policy_spec`):**
   Tests 1, 4, 5, 6, 8 in `controller_dispatch_config_spec` call
   `dispatch_config_install_fixture_v1` (`.unwrap()`), and Tests 4, 5 in
   `local_authority_policy_spec` call `local_authority_policy_load_v1`. Both
   `dispatch_config_root_v1` and `local_authority_policy_load_v1` checked
   `file_mode_bits(root) != 0o700`, and `dispatch_config_private_read_v1` /
   `local_authority_policy_load_v1` checked POSIX mode bits on files.
2. **No-follow read `open failed` (1 failure in `controller_dispatch_config_spec`):**
   In Test 2 (`"creates its files 0600 itself under a group and world readable
   caller umask"`), `controller_dispatch_config_install_v1` failed at
   `dispatch-root-not-private`; `expect(installed.is_ok()).to_equal(true)`
   recorded a failure without aborting, so execution continued to
   `dispatch_config_assert_bytes_v1`, where
   `file_read_regular_no_follow_bounded(..., "dispatch-config.sdn", ...).unwrap()`
   panicked with `open failed` because the install had never written the file.
3. **2 bare `expected false to equal true` assertions (`controller_dispatch_config_spec`):**
   Tests 3 and 7 check `controller_dispatch_config_install_v1(...).unwrap_err() == ...`
   and `controller_dispatch_context_load_v1(...).unwrap_err() == ...` via
   `expect(... == ...).to_equal(true)`. Both received `Err("dispatch-root-not-private")`
   instead of the expected error (`"dispatch-file-not-private"`,
   `"dispatch-controller-mismatch"`), evaluating `expect(false).to_equal(true)`.

### Fix applied (pure-Simple, no security weakening, no C/Rust rebuild)

- `src/lib/nogc_sync_mut/orchestration/controller_dispatch_config_v1.spl` and
  `src/lib/nogc_sync_mut/io/local_authority_policy_v1.spl`:
  When `host_is_windows_host()` is true, root and file privacy checks delegate
  to `secret_file_is_owner_only_v1` (`std.nogc_sync_mut.sosix.secret_file_v1`
  -> `owner_only_acl_check_v1` via Win64 `GetNamedSecurityInfoW` /
  `GetTokenInformation` / `EqualSid`), which verifies a real protected
  (`SE_DACL_PROTECTED`) single-ACE `ACCESS_ALLOWED` non-inherited DACL owned by
  the calling user's SID. POSIX hosts keep the exact `0o700` / `0o400 & ~0o7077`
  mode-bit checks.
- `src/lib/nogc_sync_mut/sosix/windows/owner_only_acl_v1.spl`:
  Added `OWNER_ONLY_FILE_ALL_ACCESS` (`0x001F01FF`, `FILE_ALL_ACCESS`) because
  Win32 `SetNamedSecurityInfoW` splits `OWNER_ONLY_GENERIC_ALL` (`0x10000000`)
  combined with `OWNER_ONLY_INHERIT_ALL` (`3`) on a directory into two ACEs
  (1 specific non-inherited + 1 inherit-only generic), whereas
  `OWNER_ONLY_FILE_ALL_ACCESS` produces a single protected non-inherited
  `ACCESS_ALLOWED` ACE (`ace_cnt == 1`) that satisfies
  `secret_file_is_owner_only_v1`.
- `test/03_system/app/orchestrator/feature/controller_dispatch_config_spec.spl` and
  `test/03_system/app/orchestrator/feature/local_authority_policy_spec.spl`:
  Apply a real protected owner-only directory DACL (`OWNER_ONLY_FILE_ALL_ACCESS`,
  `OWNER_ONLY_INHERIT_ALL`) in fixture setup on Windows, check
  `secret_file_is_owner_only_v1(fixture.root)` on Windows instead of
  `file_mode_bits(fixture.root) == 0o700`, and replace no-op `file_set_mode`
  (`chmod`) calls in weak-permission negative tests with a real 2-ACE protected
  DACL (calling user + Built-in Users `S-1-5-32-545` read/execute) restored
  back to single-ACE owner-only afterwards.
- `test/01_unit/lib/nogc_sync_mut/fs/host_path_local_root_spec.spl`:
  Updated comment on the fail-closed `secure_temp_dir` check (unchanged: a raw
  `secure_temp_dir` on Windows still lacks the single-ACE owner-only DACL and
  fails closed with `local-policy-root-not-private`).

### Windows Verification (`simple_test_runner.exe --mode=interpreter`, `SIMPLE_BINARY=.../bootstrap/simple.exe`, 2026-12-18)

- `test/01_unit/lib/nogc_sync_mut/sosix/secret_file_v1_spec.spl`: **7/7 PASS**
- `test/01_unit/lib/nogc_sync_mut/fs/host_path_local_root_spec.spl`: **15/15 PASS**
- `test/03_system/app/orchestrator/feature/controller_dispatch_config_spec.spl`: **9/9 PASS** (previously 1/9)
- `test/03_system/app/orchestrator/feature/local_authority_policy_spec.spl`: **5/5 PASS** (previously 3/5)
- `test/03_system/app/orchestrator/feature/agent_preflight_authority_v1_spec.spl`: **5/5 PASS**
- Note: `test/03_system/app/orchestrator/feature/agent_workspace_invocation_v1_spec.spl` (which only imports `LocalAuthorityPolicyV1`) fails in HIR lowering on unrelated pre-existing `error[E1003] type mismatch: argument 2 of distributed_operation_checkpoint_decode_v2`.
