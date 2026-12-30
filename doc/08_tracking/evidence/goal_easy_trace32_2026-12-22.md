# Goal-Easy Trace32 Windows Sparse Checkout Closure Evidence (2026-12-22)

- **Bug shard:** `doc/08_tracking/bug/db/trace32_tools_src_app_symlink_coupling_scv_admission_2026_12_16.sdn`
- **Base commit (`origin/release/1.0.0`):** `66bb007949a00fe3fe0f319fdeaf0973cbd8485a`
- **Branch:** `work/goal-easy-trace32-close-20261222`
- **Host / runner:** Windows x86_64, `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`
- **Seed SHA-256:** `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **Verdict:** **CLOSED (`fixed`)** — `blk_win_live_sparse_dangling_link_20261220` satisfied live on Windows; zero source fixes needed.

## Scope Preserved

Per the 2026-12-16 owner WAIT decision, physical git symlinks under `src/app/{cmm_lsp,mcp_t32,t32_cli,t32_lsp_mcp}`, `doc/03_plan/infra/ecosystem_presentation/repo_split_doc_tracking_inventory_2026-12-16.sdn`, and frozen `src/app/scv` were not modified. No changes were needed in `src/app/compiler_entrypoint/inventory_aliases.spl` or either trace32 spec.

## Live Windows Verification

### 1. Contract spec

Command:
```text
C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe test test/01_unit/app/tooling/trace32_src_app_symlink_coupling_contract_spec.spl
```

Result:
```text
SPEC FILE VERDICT: test/01_unit/app/tooling/trace32_src_app_symlink_coupling_contract_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0
Results: 3 total, 3 passed, 0 failed
```

### 2. Sparse checkout SCV admission spec

Command:
```text
C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe test test/01_unit/app/tooling/trace32_sparse_checkout_scv_admission_spec.spl
```

Result (16s):
```text
SPEC FILE VERDICT: test/01_unit/app/tooling/trace32_sparse_checkout_scv_admission_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0
Results: 3 total, 3 passed, 0 failed
```

### 3. Windows symlink privilege & direct dangling-link branch probe

This host supports real NTFS directory symlinks via `cmd /c mklink /D` (`exit=0`, `LinkType=SymbolicLink`, `Attributes=Directory, ReparsePoint`). Notice the repo checkout has `core.symlinks=false` (`file:D:/dev/simple/.git/config`), where tracked `src/app/t32_cli` (mode `120000`) is materialized as a 47-byte text file containing `../../examples/10_tooling/trace32_tools/t32_cli`.

In `test/01_unit/app/tooling/trace32_sparse_checkout_scv_admission_spec.spl`, parts of tests 2 and 3 are guarded behind `if not host_is_windows_host():` (to tolerate Windows hosts without symlink privilege). To verify the exact blocker resume condition — the live Windows `git diff-files` + `git cat-file blob :entry_path` dangling-link branch in `src/app/compiler_entrypoint/inventory_aliases.spl` — directly:

1. **Shell git probe** with `mklink /D` + `git update-index --add --cacheinfo 120000,<sha>,src/app/t32_cli` + `git sparse-checkout set src test` (omitting `examples/`):
   - Matching dangling link: `examples exists=False`, `git --no-optional-locks diff-files --quiet -- :(literal)src/app/t32_cli` exit `0`, `git --no-optional-locks cat-file blob :src/app/t32_cli` returned `../../examples/10_tooling/trace32_tools/t32_cli`.
   - Replaced with escaping dangling link (`..\..\..\nonexistent_outside_dir`): `diff-files --quiet` exit `1` (`:120000 120000 08e4aef9f63dcf3815d39b7d9ce4642c4772c5d6 0000000000000000000000000000000000000000 M	src/app/t32_cli`).

2. **Direct Simple interpreter probe** invoking `compiler_inventory_aliases_checked_v1(root, ["src"])` on a temporary synthetic repo under `build/test-artifacts/` (removed after run):
   ```text
   mklink_ok=true
   target_exists=false
   path_entry_present=Ok(true)
   path_final_existing=Err(PATH_IDENTITY_OPEN)
   sparse_alias_ok paths=0
   mklink_escape_ok=true
   escape_alias_err=owner: path_final_existing failed for alias 'C:/dev/wt-goal-win-lane-b/build/test-artifacts/win-alias-probe--e94c1d6ea5f9075fc57eab433a048303/src/app/t32_cli': PATH_IDENTITY_OPEN (windows-dangling-link-modified)
   ```

Both the clean absent in-checkout skip path (`git diff-files` exit 0 + `git cat-file blob :entry_path`) and the modified dangling-link fail-closed path (`git diff-files` exit != 0 -> `windows-dangling-link-modified`) executed live on Windows and behaved as designed.

## Close Evidence

- `reproducer`: `test/01_unit/app/tooling/trace32_src_app_symlink_coupling_contract_spec.spl`
- `prevention`: `test/01_unit/app/tooling/trace32_sparse_checkout_scv_admission_spec.spl`
- Receipts recorded:
  - `rcpt_goal_easy_win_t32_contract_20261222` (`crit_contract`, `pass`, 3, `windows-x86_64`, `seed`)
  - `rcpt_goal_easy_win_t32_sparse_20261222` (`crit_sparse_checkout`, `pass`, 3, `windows-x86_64`, `seed`)
- Blocker removed: `blk_win_live_sparse_dangling_link_20261220`
- Companion `.md`: none exists for `trace32_tools_src_app_symlink_coupling_scv_admission_2026_12_16`.
