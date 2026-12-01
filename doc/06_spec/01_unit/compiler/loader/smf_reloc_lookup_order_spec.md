# SMF ordered relocation lookup

Source: `test/01_unit/compiler/loader/smf_reloc_lookup_order_spec.spl`.
Requirements: REQ-05, REQ-14. Manual authored from executable scenarios;
execution and docgen status are recorded in the verification report.

The loader must attach each merged-code relocation to its full-width containing
function and preserve patch order within each function. Ordered disjoint tables
use binary search; other tables preserve the scan's behavior.

| Scenario | Expected behavior |
|---|---|
| Unordered relocation input | Per-function patches retain input order and metadata |
| Unsorted function inventory | Correct original owner and local offset |
| Partial overlap | Accept when exactly one function contains the entire patch |
| Full overlap | Reject ambiguous ownership |
| Gaps and adjacent boundaries | Reject gaps/overruns, accept exact full-width fits |
| High signed addresses | No endpoint overflow, reject invalid patch end |
| Empty input and error precedence | Empty result; unsupported kind precedes offset error |
| High overlapping intervals | Preserve overlap diagnostic without adding endpoints |
| Mixed and unnamed inventory | Preserve original scan and empty-name behavior |

This manual supplies no native execution or performance qualification.

Focused inline interpreter evidence: all nine named scenarios passed with
23 expectations. Typed helpers inspect actual Ok/Err variants and fail on an
unexpected variant. First-bucket insertion uses a key-presence guard. This
manual is maintained by hand; docgen and canonical parent/native execution
remain unqualified. Runtime/source identities are retained in the report and
evidence SDN.
