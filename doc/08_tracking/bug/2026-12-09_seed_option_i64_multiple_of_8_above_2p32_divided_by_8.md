# Seed: `Some(i64)` of a multiple of 8 at or above 2^32 decodes as value / 8

- Found: 2026-12-09, T32 broker owner work (`work/t32-broker-owner-20261209`).
- Binary: Rust seed `bin/simple.exe` (`simple run`, interpreter path), Windows.
- Status: open. Workaround in place (see below).

## Repro

```simple
fn pd(s: text) -> Option<i64>:
    s.to_int()
fn main():
    print "{pd("4294967296").unwrap()}"            # prints 536870912 (expected 4294967296)
    print "{pd("218764736400").unwrap()}"          # prints 27345592050 (= /8)
    print "{pd("2147483647").unwrap()}"            # correct
    print "{pd("1152921504606846975").unwrap()}"   # correct (odd)
main()
```

`s.to_i64()` behaves the same. A plain `i64` is unaffected; only an `Option<i64>`
payload returned from a function. Looks like a tagged-value decode that treats a
low-3-bits-zero payload above 2^32 as an inline-tagged int.

## Impact

`t32_session_id_parse` returns `Option<i64>` parts, so a T32 owner whose pid/tick
incarnation happened to be a multiple of 8 could not bind its own session ids: every
`status`/`cmd go` reported `owner_lost: ... belongs to another owner incarnation`.

## Workaround

`t32_incarnation_from` (`examples/10_tooling/trace32_tools/t32_mcp/session_identity.spl`)
now always returns an odd value. Pinned by
`test/01_unit/app/mcp_t32/session_identity_spec.spl` ("mints an odd incarnation...").
Remove the workaround once the seed decode is fixed.
