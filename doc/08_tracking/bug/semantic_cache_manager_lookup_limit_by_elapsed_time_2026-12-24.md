# A time limit by elapsed time on a shared machine

`test/03_system/app/compiler/feature/compiler_semantic_cache_manager_spec.spl`, "should rebuild
projections from admitted journal roots and CAS", expects
`lookup_p95_ms` below 11. The value is no 95th percentile: it is the elapsed time
of one single database lookup (`csm_prepare_cache_fixture_v1`,
`src/compiler/80.driver/cache/semantic_cache_manager_v1.spl`), and the spec falls
back to the interpreter.

Measured 2026-12-24, linux_aarch64, Rust seed, host with load about 60 and fast
and slow cores, the spec tied to one core, five runs each:

| | release 785fc612001 | with the database change c7d739bfae8 |
|---|---|---|
| slow core | red 2 of 5 (13, 23 ms) | red 4 of 5 (22, 21, 13, 18 ms) |
| fast core | red 0 of 5 | red 0 of 5 |

The library was measured at b01269e70b1, which has the same library files as
c7d739bfae8. That change adds 0.2 ms (fast core) to 0.8 ms (slow core) of processor
time to an interpreted lookup, and no jumps. In 600 lookups on each side single
ones took seconds of elapsed time while their processor time stayed below 0.1 s: the
case measures how long the process waited for a core.

The compile and link lanes of the same spec have the same fault, and go red on both
sides, other ones in each run. In one run per side on 2026-12-24, 7 cases were red
with c7d739bfae8 and 5 on release 5491cef531e. Red only with the change:

- "should measure the private edit compile lane" (spread 0.47, limit 0.051)
- "should measure the native link lane" (median ratio 1.81, limit 1.101; spread 3.43)

`csm_measure_perf_lane_v1` compiles and links nothing for them: "baseline" and
"candidate" are the same call of `_perf_work_iteration` with the same factor, an
arithmetic loop over a short text, timed by the wall clock. No database call is in
the timed part (found by reading). So these lanes compare a function with itself and
show the load of the host, never a slower compiler or link.

Repair: measure processor time, and take it over many lookups if the limit is meant
as a 95th percentile. Not a higher limit. The lanes have to time the real compile and
link they are named after, before and after a change.
