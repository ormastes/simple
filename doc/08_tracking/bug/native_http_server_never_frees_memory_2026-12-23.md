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

**Fixed 2026-12-24: growth while idle.** An idle `simple-erp` grew 2.1 MB a
minute, about 3 GB a day, with no client connected. `IoDriver.poll_count`
created its lists on every 10 ms tick. It now returns before that when no
descriptor is ready and no timer or file operation waits. Check:
`test/03_system/native_reclaim/idle_poll_main.spl`, run by
`pump_reclaim_native_test.shs`.

**Where a request's memory goes.** Traced with an allocation recorder on the
native server: one `/healthz` leaves about 520 small objects, 29 KB. An
earlier version of this record blamed the HTTP worker for all of it. The RSS
growth without the recorder:

| Request | Growth |
|---|---|
| refused by the worker, no handler (`/../x`), keep-alive | 19 KB |
| the same, one connection per request | 24 KB |
| `/healthz`, whose handler runs SQL | 32 KB |

No single call dominates: apart from the growth of the runtime's own tables,
the largest is under 3 KB.

**Still needed here:**
1. Drops inserted by the compiler (`nogc_ownership_recovery_plan_2026-10-19.md`).
   `event_reclaim` does not fit: the runtime has one scope per process and
   `HttpServer` runs its workers on threads
   (`event_scope_reclaim.md`, section 8), and a handler may keep what it
   allocates, so it cannot run inside a scope the server ends.
2. Writes to `PureDatabase` need promotion hooks in the engine, so that a
   write's scratch memory can be released without walking the whole database.
