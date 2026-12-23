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

Under load this is the limit that matters, not speed. Measured on the same
server with a Python client on one machine (load 22, so a lower bound):
1,800 to 3,750 requests/s for `/healthz` and the login page with 1, 16 and 64
clients, with and without keep-alive, and no failed request. The median was
0.24 to 0.5 ms with one client and about 20 ms with 64. The process grew 29 to
73 KB per request, to 7.5 GB after about 72 seconds.

**What a server can do today:** exit cleanly at an RSS limit and be restarted,
as `simple-erp` does. Running reads in a transient scope
(`std.nogc_sync_mut.sffi.transient`) and promoting the long-lived root does
free the garbage, but promotion walks everything reachable from that root on
every request. With 10,000 invoices and 10,000 payments in memory (load 14):

| Page | No scope | Scope + promote |
|---|---|---|
| journal | 3 ms | 751 ms |
| home | 343 ms, leaks 11 MB | 1,135 ms |
| reports | 557 ms, leaks 55 MB | 1,446 ms |

**Still needed here:**
1. The 40 KB per request is allocated by the HTTP worker (parser, connection,
   serializer), outside any handler. The worker should run each request in a
   scope and promote only connection state.
   Promotion must not walk the application's own unchanged data, or this costs
   more than it saves; a write barrier or a dirty list would avoid that.
2. Writes to `PureDatabase` need promotion hooks in the engine, so that a
   write's scratch memory can be released without walking the whole database.
