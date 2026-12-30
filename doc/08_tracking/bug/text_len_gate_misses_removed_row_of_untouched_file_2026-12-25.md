# The text-len gate does not see a baseline row removed without its file

Status: CLOSED (Fixed). Priority: P3. Found 2026-12-25 in the review of
`work/overlay-render-baseline-20261225`.

## Symptom

`push-text-len-unit-mix` runs `check-text-len-unit-mix.shs --changed <range>`.
It scans, and compares with the two baselines, only the `.spl` files the range
touches (`diff_scope`, `cmp_set`). A range that deletes a baseline row and
does not touch the file named in it passes, although the site is still there.
Both CI passes behave the same: the trusted first pass and the moved-base
revalidation.

No new violation gets through: the site was there and excused before. But the
baseline and the tree drift apart, and the next person to edit that file is
blamed for a site they did not write.

## Reproduction

At ca056055b1d, delete the row
`src/lib/common/crypto/x25519_mlkem768/raw_workload_binding.spl _raw_append_text value`
from `scripts/check/text_len_bounded_byte_scan_baseline.txt` and commit:

```
--changed HEAD~1..HEAD
PASS — 0 touched .spl file(s) in HEAD~1..HEAD under src/lib src/app src/compiler; nothing to ratchet
```

Then append a comment line to that file and commit:

```
--changed HEAD~1..HEAD
FAIL — 1 touched file(s) checked, 0 new / 0 stale unit-mix row(s), 1 new / 0 stale len()-bounded byte scan(s)
```

## Proposed fix

In `--changed` mode, add to the scope every file named in a row that the range
removes from either baseline (`git diff <range>` on the two files). The site
then fails as new in the change that removed its row. Pin it with a selftest
case: row removed, file untouched, expect FAIL.
