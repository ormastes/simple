# Windows phase ladder resource measurements

Source: `test/01_unit/scripts/windows_phase_rung_metrics_spec.spl`.

The Windows phase ladder supervises one complete rung using the existing native
Job Object owner in monitor mode. The elapsed field includes supervisor setup
and command execution, but excludes endpoint file inventories and post-exit
sampler shutdown. Use matching helper-cache states for a baseline and candidate.

The sampled peak sums the working sets of job members, including shared pages
per process. The raw receipt contains sampling gaps and a separate Windows
peak commit counter. Cache, handoff, and runtime cache fields count logical
regular-file bytes at endpoints. Combined bytes include the external default
runtime cache when it is outside the rung, without double-counting a retained
cache within the rung; ambiguous overlapping roots report unavailable.

The sampler observes free volume KiB every five seconds and at endpoints. It
reports the minimum and observation count for both the ladder and runtime
volumes. These are volume-wide observations (possibly the same volume, affected
by other processes), not exact per-build allocated or transient bytes. Do not
sum their minima. Missing observations report unavailable rather than zero.

The Windows fixture starts a child holding 20 MiB for six seconds, writes five
handoff bytes, and grows a nested runtime cache. It checks propagated exit 17,
interior volume samples, and deduplicated totals. A second workload verifies
that the external default cache is included. A deliberately broken supervisor
must emit unavailable RSS. Run the fixture through the SPipe spec above.

The native Windows deadline fixture supervises a shell with a sleeping child.
A real Job Object timeout must return 124 and publish a fresh quiescence
receipt with at least one RSS sample. A workload returning 124 itself, or a
deadline already expired at launch, must not produce checkpoint eligibility.
