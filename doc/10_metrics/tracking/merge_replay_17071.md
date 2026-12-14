# Concurrent release seal regression

Two PRs updated distinct rows in the TODO database. Merge `95e97be2d700277c7d6bdc1d84ed541551eff399` retained both original fingerprints. The committed audit found two seals and failed. The reviewed repair in [#17069](https://github.com/ormastes/simple/pull/17069) changed only sidecars.

## Replay

On Linux x86-64, `sh test/01_unit/scripts/gh_pr_sdn_release_replay_test.shs` used the original parents as branches of an isolated local repository. The test requires full history and xxhsum. Sync verified the committed seals and pushed to the fixture only. The test confirmed both parent IDs and compared the entire resulting Git tree with `7a47f750d9be23ff542de6460466e91cacd1e530`. They matched. The run took 10.74 seconds with peak RSS of 166,244 KiB as measured by GNU time.

## Additional controls

- A simulated release update immediately after fetch previously returned success. Seven remote revision cases now cover concurrent changes, partial remote output, a stable push and stale dry runs.
- The inventory controls cover incomplete Git and comparison output and Unicode paths. The existing four committed-seal checks and three sync selftests also passed.
- The generated 2,496-row fixture matched an independent tree in seven Git calls on the batch path. A small mixed-policy fixture exercised the fallback without Perl.

These checks apply to the sync helper. A release change after its final observation or an independent merge bypassing the helper can still require a repair. TODO 1288 tracks this gap.
