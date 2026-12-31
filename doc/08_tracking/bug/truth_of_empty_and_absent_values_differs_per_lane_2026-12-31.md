# The truth of an empty or absent value differs per lane

**Status:** open
**Severity:** P2
**Found:** 2026-12-31

What `if x` and `not x` answer. Linux aarch64; seed `fb5428f32c64`, Stage 2 `4e4a27d11abe`, HIR interpreter at bc3d974b8cf5.

| Value | Seed interpreter | Seed JIT | HIR interpreter | Native (Stage 2) |
|---|---|---|---|---|
| `not nil` | true | **false** | true | true |
| `not None` | true | **false** | true | **false** |
| `if []`, `not []` | false, true | **true, false** | false, true | **true, false** |
| `""` in an `any` | false, true | false, true | false, true | **true, false** |
| `""` as `text` | false, true | **true, false** | false, true | refused: E-TYPE-BOOL-TEXT |
| `"{not n}"`, `n` an i64 of 0 | `true` | `true` | not run | **`1`** |

In every lane `not x` is the opposite of `if x`; the lanes disagree on `if x` itself. Nothing is reported.

Program: `test/fixtures/repro/goal_p2/not_of_empty_and_absent.spl`; the last row is the third line of
`test/fixtures/repro/goal_p2/not_of_untested_accessor.spl`. Found in the review of PR #22647, which did not cause any of it.

A rule is needed first: an empty container is false, as in both interpreters, or not a condition, as native already
says for `text`. An absent value is false in any case.
