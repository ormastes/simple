# AOT fence roster verification for TODO 1270

[PR #17033](https://github.com/ormastes/simple/pull/17033) records the Linux x86-64 checks and independent review of `1cb3ff81135f4e4f4883c8d26c63df50cc8e7740`. The 55 missing entries comprise 26 additional runnable checks and 29 documented exceptions in `scripts/check/aot_fence_roster_optout.txt`.

| Shell check | Result | Script SHA-256 |
|---|---|---|
| `sh scripts/check/check-aot-lane-fences.shs --roster` | 85 scripts accounted for | `3be361cefec4f121621ceda172b8d0f8d45d8285dce534af26b63dc3ba9080b6` |
| `sh test/fixtures/check/aot_roster_status.shs` | 8 exit-status cases and 4 compiler selection conventions passed | `f212945f57e40fcd7bd735b68bd85984ac5f5b4a72f2ecf32bdf19d73f5a5bf0` |

This closes roster accounting only. The full aggregator exposed focused entry and worker admission failures tracked separately in TODOs 1271 and 1272.
