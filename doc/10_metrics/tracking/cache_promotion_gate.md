# Promotion gate acceptance for TODO 1430

Linux x86-64, source `f95b62c80ae194f3661d3a2ba4a15393ea064e40`. The original spec could not import
`compiler.driver.cache.promotion.promotion_gate`. The restored decision
does not publish cache entries.

The compiler-library interpreter ran the first six groups and the final
schema group separately. The first run used the original imports. The
schema group added the unsigned encoder import. The implementation was
unchanged between runs. All 27 examples passed.

| Group | Passed |
| --- | ---: |
| Accepted merge strategies | 3 |
| Rejected merge strategies | 4 |
| Fetch freshness and reachability | 3 |
| Tree, identity and builder trust | 4 |
| Receipt identity and provenance | 7 |
| Developer namespace policy | 3 |
| Schema and trust | 3 |

The scoped dangling-reference checker reported zero findings for
the promotion gate, receipt module and promotion gate spec.
The wider census remains under TODO 1444. These results cover the pure
decision with fixture data. Deployed compiler behavior and remote
publication were outside this test.

Receipt artifact digests identify the test file and checker script respectively.
