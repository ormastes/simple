# Repository hygiene investigation

[PR #17064](https://github.com/ormastes/simple/pull/17064) at `8935d9e3dc8731a8777e779e8503cce499d20506`. Linux x86-64. The release scan used the working tree based on `493fcd45257` before the rebase onto `c4f82643c09`.

## Release scan

`sh scripts/check/check-repo-hygiene.shs` exited 1 both times.

| Diagnostic | Before | After |
|---|---:|---:|
| New or modified forbidden extension | 222 | 219 |
| Stale historical fingerprint | 5 | 0 |
| Generated package name reported as source directory | 18 | 0 |
| Numbered artifact audit | 1 | 1 |
| Total violations | 246 | 220 |
| Matching historical fingerprints (warning) | 44 | 29 |

The remaining 219 files comprise 210 Python, eight shell and one Bash file. The changed-path audit reported 31 numbered artifacts across 6,676 paths. The 15 plugin builders and three runtime checks moved to `.shs`. The unit map and exact project name now govern manifest-only directories. Extra files, missing manifests and unknown units fail the check.

## Stale fingerprints

Each of these paths had changed and also counted among the new or modified files. Removing the old fingerprint leaves the changed file in violation. No replacement hashes were accepted.

- `./scripts/bootstrap/run-process-group-bounded-log-windows.py`
- `./scripts/bootstrap/stage4-tools-only.sh`
- `./scripts/bench/checker-performance.py`
- `./scripts/check/compiled-check-tree.py`
- `./scripts/bootstrap/bootstrap-windows.sh`

## Warning-only behavior

`sh test/fixtures/check/hygiene_warning_checkout.shs` passed three clean Git snapshot cases with the real guard and its child checks. The matching fingerprint produced one warning, zero violations and exit 0. Changed content produced exit 1 and both modified and stale diagnostics. Deletion produced exit 1 and a stale diagnostic.

Runner SHA-256 `5ac53aa41195860511f76786245f2af8488e42adc46733ad92fc43ed7ea2aee6`

```text
PASS 3 clean checkout fingerprint cases
PASS — 16 hygiene inventory cases checked
```

## Scope and follow-up review

From the original TODO 1252 revision `66eb7034271` to `493fcd45257`, the extension baseline and tracked extension paths were unchanged. Two existing, unbaselined Windows retention scripts changed content. The release scan reproduced the reported 246 violations.

Following review, the name must be inside the project section. Both the correct project and a misplaced name were checked separately. The revised naming check accepted all 55 live unit directories. The full scan counts above predate this additional section check.
