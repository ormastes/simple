# Secure Pure-Simple Web and Database Servers

## Linux peer comparison

The current nginx, SQLite, PostgreSQL, CPU-only and CUDA comparison status is
documented in
`doc/09_report/perf/linux_secure_server_compare_2026-08-14.md`. Status is WARN:
the available temporary native artifacts fail correctness/readiness before a
fair benchmark can begin. No GPU acceleration claim is made for socket or
storage protocol work. Optional GPU compute must remain dynamically selected,
must not load in CPU-only mode, and may return only a validated bounded result
receipt to the CPU owner of server/database/filesystem state.

This guide is the canonical operator/developer map for the Phase-6 server
lane. It describes current repository state, not an advertised production
claim. The lane remains blocked until its executable evidence passes on an
admitted Stage-4 self-hosted CLI.

Continuation audit (2026-08-16): the audited detached baseline was
`00496db6f95a12dfc7d7c0ecd21648093be61322`, equal to the then-local
`origin/main`. Documentation-only inspection ran no build or test.

## Ownership and Reachability

| Surface | Canonical owner | Current reachability |
|---|---|---|
| Shared HTTP protocol policy | `src/lib/common/net/http_core.spl` | Owns transport-neutral limits, header/body policy, path safety, route matching, and bounded chunk decoding. The sync parser/router delegate to it; this structure is not live-listener evidence. |
| Synchronous HTTP listener and routing | `src/lib/nogc_sync_mut/http_server/{server,parser,router,response,static_file}.spl` | The capability-gated plaintext-development listener binds, accepts, obtains peer identity, performs bounded parsing, dispatches, adds default security headers, writes, and closes; runtime evidence remains blocked. |
| Asynchronous HTTP stack | `src/lib/nogc_async_mut/http_server/` | Separate stack; do not use its benchmark fixtures as proof for the synchronous production entrypoint. |
| HTTPS composition | `src/lib/nogc_sync_mut/http_server/tls_server.spl` | **Not production reachable:** missing/invalid material and absent encrypted transport fail closed; GAP-TLS-3 still blocks HTTPS. |
| Database protocol and capsule | `src/lib/nogc_sync_mut/database/server/` | Pure-Simple bounded TCP + memory transports, authenticated sessions, sequential state owner, capability/transaction/durability tier, and bounded batch/range surface; runtime evidence remains blocked. |
| Database persistent store | `src/lib/nogc_sync_mut/database/core.spl` and `atomic.spl` | `durable_commit` persists through `SdnDatabase.save()` before acknowledgement. |

Production wrappers must execute cached compiled artifacts. A benchmark,
in-memory transport, Rust seed, raw-source launcher, or foreign server is not
equivalent evidence for either canonical path.

## Security and Durability Contracts

HTTP must reject unsafe input before router dispatch: oversized request lines,
header counts/lines or bodies; malformed or conflicting framing; unsupported
transfer coding; traversal; exhausted read/keep-alive budgets; and timeout.
Security headers and request identity must be applied on the same real accepted
connection path. TLS startup must fail closed when certificate/key material is
missing or invalid. Until the TLS gaps named in `tls_server.spl` are repaired,
the guide must not describe HTTPS as production-ready.

**Check a length that a peer sent before you allocate with it.** An allocation
that fails, or whose size is negative or absurd, ends the process with
`panic: out of memory: ...` and exit code 1 (since #19739). It no longer gives a
short array, an empty text or a null address, and `rt_realloc` no longer returns
null with the old block kept. So a peer that chooses the size of an allocation
can stop the whole server. Refuse a length above the limit of the protocol, or
below zero, with a protocol error first. Inside the SimpleOS kernel the same
mistake halts the machine.

Plaintext requires both `SecureServerPolicy.plaintext_dev(capability)` and
`start_plaintext(capability)`, where the capability is minted from a non-empty
audit reason. `start()` never opens plaintext. Request lines are measured before
whitespace normalization and must have exactly three SP-separated components;
EOF before the request-line/header terminator rejects as incomplete framing.
Failure to obtain the socket peer address also closes before dispatch. Default
CSP, nosniff, frame-denial, and referrer headers are applied before writing;
HSTS is reserved for a genuinely encrypted connection.

`SecureServerPolicy.max_connections` is positive and defaults to 128. A shared
`ConnectionAdmission` atomic handle claims a slot before thread spawn, closes
boundary+1 immediately, and releases after either threaded or synchronous handler
completion. Worker copies retain the atomic handle, not a copied counter.
The handler wrapper registers release with `defer` before application dispatch,
so early return or unwinding cannot strand capacity.

The shared-core extraction left the synchronous wrapper responsible for
rejecting *every* non-empty `Transfer-Encoding`, because that transport does
not implement any transfer coding. The continuation fix restores that
fail-closed boundary. `SecureServerPolicy.max_response_bytes` and the canonical
writer now prepare one bounded complete response (or one bounded hardened 500)
and use `write_all`; if even the fallback cannot fit, the connection closes
without emitting a partial response. These changes remain code-only until the
focused Stage-4 commands pass.

The present TLS configuration check recognizes only a hex-DER envelope. The
existing certificate owner can parse PEM X.509, but exposes no typed parser for
the configured hex-DER private key and no certificate/private-key correspondence
check. Alongside GAP-TLS-3, that exact validation gap blocks production TLS.
`tls_server_accept` closes its owned TCP stream on every current failure.

All synchronous `SimpleHttpServer` startup APIs return `Result<(), text>`.
The example and loopback-only LLM Caret callers handle that result explicitly;
non-loopback messaging hosts preserve production intent by calling `start()`
and receiving the TLS-required error rather than minting plaintext authority.
The native line-reader boundary exposed to this parser is a 4096-byte buffer
(4095 payload bytes plus terminator), so the truncation detector uses that
boundary even though configured logical maxima may be higher.

Database `OPEN` requires both `as=<principal>` and `credential=<secret>`.
`CapabilityTable.register_authenticated` refuses empty credentials, and
`authenticate_principal` hashes the candidate and compares all 64 digest
characters; missing, wrong, and unknown credentials use the exact stable
`ERR code=auth msg=authentication failed` response and must not echo or log secrets. All later operations are
session-scoped and deny by default unless the captured capability explicitly
grants the table/access pair.

The established commit order is precheck, capture undo state, apply in memory,
persist with `save()`, then acknowledge. The implementation now uses a
sequential capacity-one mutation owner, persists row-version fields and commit
receipts in the same atomic save, and bounds batch/range requests and responses.
These claims remain implementation-handoff status until focused scenarios
execute on an admitted Stage-4 CLI.

The concrete DB surface includes `DbServerCapsule`, `DbTransport`,
`DbListener`, `TcpDbTransport`, `TcpDbListener`, `DbListenerControl`,
`DbStopControl`, `AuthenticatedPrincipal`,
`CommitIdentity`, and `BoundedQuery`. Production and scripted drains share
`bounded_message_response`, so neither structurally bypasses the final encoded
response-byte check; runtime TCP proof remains uncredited.

The continuation DB fix uses byte-compatible slice bounds when parsing an
argument after `index_of`, preserving quoted and unquoted multibyte UTF-8. The
new lifecycle fixture uses `DbListenerControl.local_addr()` to bind an
ephemeral loopback listener, prequeue one client, exchange `OPEN`, observe EOF
session cleanup and zero active connections, close, and rebind after both
normal completion and explicit stop. After two review cycles, every control
copy references one scalar mutex lease/terminal-close receipt around its
owner-local listener; bounded accept and close serialize through that gate
without class-valued mutex payloads. The stopping domain retains only `DbStopControl`,
observes its positive accept-attempt receipt, requests stop, and lets the
serving owner close after the bounded accept returns. The owner rechecks stop
after accept and closes a just-completed transport before auth or dispatch; the
adjacent fixture requires an empty response and zero accepted/session state. This is the
required real-owner shape, but it remains uncredited until executed on the
admitted Stage-4 CLI.

## Password Logins beside Other Clients

A password check (Argon2id, 64 MiB) must not run in the event loop of a
server. `std.nogc_async_mut.net_service.password_pool` checks passwords in a
few jailed child processes and answers through the service pump. The interface
is the header of that file, the rules for a service are in section 4.1b of
`doc/03_plan/os/services/simpleos_advanced_services_plan_2026-12-22.md`.

- Start it before the service listens and before it gives up root rights. A
  service that starts as root names two things: `run_as`, the identity of the
  workers, and `service_uid`, the user it will be itself. They must be the same
  user, because only root can end a process of another user; otherwise the pool
  does not start and says so. A worker that is started again later has the
  service's own identity and the same jail (no file, no network, no new
  process, no debugger).
- There is no cost to set: the pool checks with `password_policy_login_v1` of
  `std.common.crypto.purpose` (64 MiB, 3 passes, 4 lanes), which takes it from
  `account_kdf_profile` of `std.common.account`. Pass `""` for an
  unknown name and for an account without a password; that and a damaged record
  take the same time as a real check. A record with a lower cost would take
  less time and give the account away; ssod, ftpd and sshd have none, because
  `std.common.account` refuses such an accounts file.
- The service cannot leave a core dump and its own user cannot attach a
  debugger or read `/proc/<pid>/fd`, from the start of the pool on: passwords
  pass through it. To debug it, attach as root. `privdrop_self_v1` keeps this
  for a process that has started a worker; services without a pool are not
  changed.
- systemd: `KillMode=mixed`. With the default every worker gets the stop signal
  together with the service, and the drain cannot finish the open checks.
  Workers have their own session, so Ctrl-C in a terminal reaches the service
  only. If the program file has file capabilities (`setcap`), the kernel forgets
  at the start of a worker that it ends with the service, so the worker asks for
  it again before it enters its jail. If the service is killed, its workers end with it; they follow the
  thread that started them, so the pump must stay on one thread.
- `memory_mib` limits the number of workers: each needs 96 MiB. A worker gets
  160 MiB of address space, twice what a check needs.
- `deadline_ms` is elapsed time. A check needs about 0.2 s of processor time; at
  a load of 55 on 20 processors it took up to 5 s, nearly all of it waiting for
  a processor. A worker that is late is ended, and the address is charged one
  failure (`record_cancelled`), the account none. That was seen at a load of 53
  with the worker held on one core; the audit log then has
  `action=password_worker` with "password worker <pid> stopped". Many of these
  mean that the host is too busy for logins.
- An answer that is there counts, however late the service looks at it. While the
  service does not get to everything that is ready in one round (64 descriptors),
  a late worker gets its deadline a second time; it ends at the latest
  2 x `deadline_ms` (10 s) after it got the check, plus one round. That second end
  answers Unavailable and charges nobody. Its place counts as taken until then.
- An answer that arrives when the login time of its client is over may still log
  this client in, once: finished answers are handed over before the login time is
  looked at. While not everything was looked at, a client whose check a worker has
  stays for that check, at most 2 x `deadline_ms` and one round. A client that has
  gone, a check that still waits, and a stop of the service get no such time.
- A killed worker can take seconds to vanish on a busy host. Its place gets a
  new process at the usual restart time, so there are at most two processes for
  one place, and up to workers x 96 MiB more than `memory_mib` can be in use. When
  both linger (a process that hangs in the kernel), no third one starts. Other
  workers go on, and a full queue answers Busy; without any worker each check is
  answered with Unavailable after the second failed start. No client hangs.
- A service that starts as root and gives its rights up must give the audit log
  to its new user. It ends itself when it cannot write an entry.
- A client that hangs up does not escape: its check is finished and the answer
  goes to the service's `late` function, which must count a NoMatch.
- A session must not ask for the next check when it gets Busy, Unavailable or
  NoResult: the pump then ends its client (`password_check_repeated`).
- One client address gets a quarter of the places, then Busy. An IPv6 network of
  64 bits is one address, here, in `max_connections_per_peer` and in the
  throttle (`peer_limit_key` of `std.common.net.peer_address`). The pump makes
  the key itself; `AuthThrottle` takes the key it is given, so a service calls
  `peer_limit_key` once, before `delay_ms`, `grant` and `record`. Clients behind
  one address share them: raise `waiting_per_worker` for such a network.
- What each answer means for the client and the throttle is in the table of
  4.1b.
- The memory budget of a pump covers the queues of `max_connections` places and
  64 MB. A service whose sessions hold more says how much each one may hold
  (`pump.sessions_hold(bytes)`, before `listen`). Over the budget the server goes
  on: a free place is used again, no new one is made (`memory_budget` in the audit
  log), one line tells it. A free place keeps its memory, so in practice this
  lasts until a restart.
- When logins stop with Unavailable, look for `action=password_worker` in the
  audit log. "it made a system call that is not allowed (SIGSYS)" after an
  update of the C library means that the list in
  `src/runtime/runtime_privdrop_v1.c` (`rt_privdrop_jail_system`) needs the new
  call. The list was run on aarch64 with glibc; x86_64 and riscv64 use the
  same list and have not been run.
- Linux only; elsewhere every check is Unavailable.

## Evidence Map

- Acceptance ledger and resume blocker:
  `doc/03_plan/agent_tasks/simpleos_production_master_plan_completion_status.md`
- SPipe acceptance criteria: `.spipe/secure_pure_simple_servers/state.md`
- Existing web designs:
  `doc/05_design/ui/web/simple_web_server_lib_api.md`,
  `simple_web_server_split.md`, and `simple_web_server_example.md`
- Database owner map and durability caveats:
  `doc/00_llm_process/feature_expert/database_sql/skill.md`
- Existing executable DB scenarios:
  `test/03_system/database/server/db_server_tier_spec.spl` and
  `db_durability_spec.spl` (the legacy mirror copies, retired 2026-11-27, were not
  separate acceptance evidence).
- Final requirements, NFRs, architecture, detail design, test plan, and agent
  plan share the slug `secure_pure_simple_servers` in their canonical trees.
- Focused modern web and DB scenarios and mirrored manuals live under
  `test/03_system/{web/server,database/server}/` and
  `doc/06_spec/03_system/{web/server,database/server}/`.
- Shared HTTP policy regression coverage lives at
  `test/01_unit/lib/common/net/http_core_spec.spl`; its mirror is
  `doc/06_spec/01_unit/lib/common/net/http_core_spec.md`.
- TLS blockers GAP-TLS-1..3 have matching open records under
  `doc/08_tracking/bug/`; GAP-TLS-3 blocks production HTTPS completion.

## Focused Verification (Run Once After CLI Admission)

Temporary staged-binary probe (2026-08-14):

- Path: `build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple`
- SHA-256: `5883722a6cafd17006ecab001e714e9e43774014bf44b1af459a92bd142099f5`
- Version: `simple-bootstrap 1.0.0-beta`
- Provenance: `build/bootstrap/stage3/x86_64-unknown-linux-gnu/stage2-command.transcript`
  records an LLVM `native-build` of `src/app/cli/bootstrap_main.spl` with
  `SIMPLE_NO_STUB_FALLBACK=1`.
- Unverified operator observation: the one HTTP `check` attempt and one focused
  web `test` attempt each
  returned `error: unknown command`; this bootstrap-stage command surface is
  healthy enough to identify itself but is not an admitted verification CLI.
  No acceptance criterion is credited and the deployed failing wrapper was not
  re-probed.
- Unverified operator observation from the final bounded native route: one
  `native-build` used the transcript's
  `x86_64-unknown-linux-gnu`, LLVM, `core-c-bootstrap`, compiler/app/lib source,
  entry-closure, two-thread, dynload, runtime-authority, bootstrap, and
  no-stub-fallback settings with entry
  `test/03_system/web/server/secure_pure_simple_web_server_spec.spl` and output
  `build/verify/secure-pure-simple-web-native/secure_pure_simple_web_server_spec`.
  It exited 1 before linking: HIR could not infer the `ANY` field `error?` in
  the focused spec. No executable was produced, so the conditional execution
  step did not run. Per the single-route constraint, no flag variant or retry
  was attempted and no runtime acceptance is credited.

```sh
env SIMPLE_BOOTSTRAP=1 SIMPLE_NO_DEPRECATED_WARNINGS=1 SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_NO_STUB_FALLBACK=1 timeout 300 build/bootstrap/stage2/x86_64-unknown-linux-gnu/simple native-build --target x86_64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --source src/compiler --source src/app --source src/lib --entry-closure --threads 2 --cache-dir build/verify/secure-pure-simple-web-native/cache --mode dynload --entry test/03_system/web/server/secure_pure_simple_web_server_spec.spl --runtime-path build/bootstrap/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority -o build/verify/secure-pure-simple-web-native/secure_pure_simple_web_server_spec
```

Observed result (no retained immutable command receipt): exit 1,
`hir: Unsupported feature: cannot infer field type while
lowering main: struct 'ANY' field 'error?'`.

Use the admitted self-hosted binary, record its absolute path, SHA-256, and
adjacent admission/provenance receipt, and do not repeat an unchanged passing
command. The authoritative exact order (including maintenance, docgen,
dependency, audit, layout, and whole-suite gates) is
`doc/03_plan/sys_test/secure_pure_simple_servers.md`. Its focused runtime core
is:

```sh
"$ADMITTED_STAGE4_SIMPLE" check src/lib/common/net/http_core.spl
"$ADMITTED_STAGE4_SIMPLE" check src/lib/nogc_sync_mut/http_server
"$ADMITTED_STAGE4_SIMPLE" check src/lib/nogc_sync_mut/database/server
"$ADMITTED_STAGE4_SIMPLE" test test/01_unit/lib/common/net/http_core_spec.spl --mode=interpreter
"$ADMITTED_STAGE4_SIMPLE" test test/01_unit/lib/http_server/chunked_rejection_spec.spl --mode=interpreter
"$ADMITTED_STAGE4_SIMPLE" test test/03_system/web/server/secure_pure_simple_web_server_spec.spl --mode=interpreter
"$ADMITTED_STAGE4_SIMPLE" test test/03_system/database/server/db_server_tier_spec.spl --mode=interpreter
"$ADMITTED_STAGE4_SIMPLE" test test/03_system/database/server/db_durability_spec.spl --mode=interpreter
"$ADMITTED_STAGE4_SIMPLE" test test/03_system/database/server/secure_pure_simple_db_server_spec.spl --mode=interpreter
"$ADMITTED_STAGE4_SIMPLE" test test/03_system/os/simpleos_riscv_network_gate_spec.spl --mode=interpreter
```

Each changed SSpec also needs one `sspec-maintain scan`,
REQ/AC traceability, deliberate-red calibration, `0 stubs`, and an operator-
readable mirrored Markdown manual. The whole interpreter suite is the final
release-bound gate, not a substitute for the focused scenarios.

At this audit point the mirrors are hand-authored, not current docgen receipts.
The secure web scenario's manual-step and boolean-wrapper quality findings were
corrected in the unexecuted working spec; a fresh maintenance scan and
generated-manual review are still required before AC-10 can pass. Static source
shape, historical seed diagnostics, and unexecuted fixtures cannot upgrade
those gaps.

## Update Rule

When server interfaces, policies, specs, evidence commands, or blockers change,
update this guide, its TLDR, both expert skills, and the Phase-6 ledger in the
same change. File every discovered unresolved implementation defect under
`doc/08_tracking/bug/` with file/line and unblock condition.

## Connecting out: `NetClient`

A program that connects to others (FTP, SSH, a terminal) uses `NetClient` from
`std.nogc_async_mut.net_service.client`, not sockets of its own. `begin_connect`,
`begin_read` and `begin_write` return at once; `step(handle, budget_ms)` waits at
most that long and moves every operation of the client. `net_connect_wait` and
`NetConn` are for callers that may block. IPv4 only, no TLS yet.

- `NetClient.standalone(limits)` makes a client with a driver of its own. One can
  serve the whole program. One that is no longer needed is ended with
  `shutdown()`; without it, the descriptor of its driver stays open.
- `NetClient.new(driver, limits)` works on the driver of another owner, such as a
  pump. `shutdown()` then ends only what the client began; the owner closes the
  driver.
- A name can lead to any address, also 127.0.0.1 or 10.0.0.0/8. Where the host
  comes from somebody else and that is forbidden: `begin_resolve`, check every
  address, then `begin_connect` to the checked address, not to the name.
- The limits count for one client, not for the program: `net_connect_wait` makes a
  client for each connection.
- A program that runs for long puts each round of its loop into a memory scope
  (`std.nogc_async_mut.service.event_reclaim`), or it grows with every operation.
  The client hangs off the root of that scope. In a server on the service pump
  the pump has this scope already.
- The client copies what it is given and hands out copies. Host, data and result may
  be made, used and dropped in any scope, and the caller may change or wipe its
  own list as soon as `begin_write` returned.

Example of both: `test/03_system/net_service/net_client_main.spl` (`LoopRoot`).
