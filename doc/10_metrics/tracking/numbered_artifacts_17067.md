# Numbered artifact audit

[PR #17067](https://github.com/ormastes/simple/pull/17067) at `eb1b69439cd1a5d5c434b629123d2c8d51f3674c`. Linux x86-64, merge base `09d522ffd65a398a51437e6d673c90c54fc467c2` with origin/main.

The 31 previously flagged document paths now use stable names. Domain versions, feature identifiers, published commit references and executable spec names were retained. The migration checked 127 relative links, corrected 30 pre-existing broken link occurrences and verified 35 source hashes. All 36 executable spec edits were confined to documentation. No runtime behavior was exercised by this metadata check.

The old guard accepted a nonexistent revision as an empty comparison. The new discovery fixture covered 12 cases including failed Git enumeration, valid empty inputs, renamed paths and spaces. The live command `sh scripts/audit/numbered-artifact-guard.shs --changed-from 09d522ffd65a398a51437e6d673c90c54fc467c2` exited 0. Git skipped exhaustive rename similarity matching. Both additions and rename destinations are checked, so unmatched additions remain in scope.

Runner SHA-256 `0280ff63f6d81e333ca78e2e1b572109034362d60e465b41c1bd6364c0c7d4c9`

```text
numbered-artifact-guard self-test: PASS
warning: exhaustive rename detection was skipped due to too many files.
warning: you may want to set your diff.renameLimit variable to at least 5313 and retry the command.
PASS — 6700 path(s) classified in --changed-from, 0 numbered artifacts
```

The separate forbidden-extension check remains open under TODO 1286.
