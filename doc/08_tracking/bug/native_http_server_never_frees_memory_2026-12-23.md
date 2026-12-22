# Native servers never give memory back

**Status:** open. **Severity:** P1 for long-running native servers.
**Lane:** native-build, aarch64 Linux.

Native code has no collector, and nothing frees a request's garbage. Measured
on the native `simple-erp` server (load about 8):

| Request | Growth |
|---|---|
| `/healthz` (300-byte reply) | about 40 KB |
| a write, 400 to 2,000 invoices | 0.33 to 0.5 MB |
| a page aggregating 2,000 invoices | about 3 MB |

RSS went from 10 MB to 2.9 GB over 4,000 writes and 3,300 reads; a restart on
the same file used 145 MB.

**What a handler can do today:** run read-only requests between
`transient_scope_begin()` and `transient_scope_end()` from
`std.nogc_sync_mut.sffi.transient`, promoting the response and any long-lived
root, and exit cleanly at an RSS limit. `simple-erp` does both.

**Still needed here:**
1. The 40 KB per request is allocated by the HTTP worker (parser, connection,
   serializer), outside any handler. The worker should run each request in a
   scope and promote only connection state.
2. Writes to `PureDatabase` need promotion hooks in the engine, so that a
   write's scratch memory can be released without walking the whole database.
