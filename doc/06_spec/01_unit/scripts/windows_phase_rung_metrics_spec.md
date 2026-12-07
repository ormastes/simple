# Windows phase ladder resource measurements

Each supervised rung writes `windows-rung-metrics.sdn` and its raw
`windows-rung-rss.env` beside the ladder attempt receipt. The elapsed interval
includes Job Object supervisor setup and teardown. Helper compilation on a
cold host belongs to that interval. Use matching helper-cache states for a
baseline and candidate comparison.

The sampled peak sums the working sets of job members, including shared pages
per process. The raw receipt contains sampling gaps and a separate Windows
peak commit counter. The cache and handoff fields count logical bytes of
regular files at the two endpoints, before the workflow prunes its cache.
Transient disk usage and allocated filesystem blocks require separate evidence.

The Windows fixture starts a child holding 20 MiB, writes five handoff bytes,
preserves a four-byte cache file, and exits with status 17. It checks the
resource receipt and propagated exit code. A separate supervisor setup failure
must emit an unavailable RSS value. Run the fixture through
`test/01_unit/scripts/windows_phase_rung_metrics_spec.spl`.
