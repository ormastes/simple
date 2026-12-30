# The public sync DNS files do not compile natively: `.size()`

- Status: OPEN. Severity: P2. Found 2026-12-24 with rc.78, release `fc87d5aa46a`.
- Files: `src/lib/nogc_sync_mut/dns/resolve.spl` (7 lines), `parse.spl` (15),
  `utilities.spl` (8), `build.spl` (1).

`native-build --release` of a program that uses `std.nogc_sync_mut.dns.build` stops:

    [ERROR] MIR shard error: MIR lowering error: unresolved method call: size ... src/lib/nogc_sync_mut/dns/resolve.spl:7:8

`.size()` on text and on a list is accepted by the interpreter and refused by native
code. The compiler named `resolve.spl` only; the other files were blocked behind it, so
they may have more faults. `build.spl` and `parse.spl` import `resolve.spl`.

Not affected: `wire.spl`, `types.spl` and `query.spl` of the same folder and all of
`nogc_async_mut/dns` have no `.size()`; the network client uses the latter. No file under
`src` outside the folder imports the four files.

Repair: `.len()` for `.size()`, and a native test that builds a query with
`dns_build_a_query` and reads an answer with `parse.spl`.
