# Independent live combined-unit cache lease

Executable: `test/02_integration/compiler/driver/native_build_file_pool_live_lease_spec.spl`.
Process fixture: `test/fixtures/native_file_pool_live_lease/main.spl`.

**NOT_RUN.** Requires a source-matched full self-hosted compiler. The subprocess
uses the actual combined-unit admission and canonical OS-held cache lease; it
does not pretend to compile a module.

1. Create a real cache scope and stale object; publish request/policy/queue
   bindings, actual parent-issued owner and unit round evidence.
2. Start a distinct subprocess that obtains its own canonical cache lease and
   writes its real lease-directory readiness receipt. Release both the parent
   and file-owner leases while the subprocess is actually alive.
3. An independent sweeper must remove nothing while the unit lock remains held.
4. Require an actual bounded process wait timeout, kill and confirmed terminal
   retirement. Only then may the canonical stale policy remove the stale
   object. If retirement is unconfirmed, retain all input and refuse cleanup.

Production also binds each explicit parse, file-pool owner and combined unit
to the same admitted cache root and registry before claims and holds the
independent process lock through its actual return. A process killed by the
outer watchdog releases its OS lock; existing stale-lease probing handles the
directory. No permanent lease or stale-policy bypass is introduced.
