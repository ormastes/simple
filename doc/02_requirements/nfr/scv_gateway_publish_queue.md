# SCV gateway publish queue v1 NFR

- NFR-SCV-GHQ-001: max 64 jobs per local queue; queue image max 1 MiB;
  no remote payload duplication.
- NFR-SCV-GHQ-002: bounded lease duration (1–3600 seconds), retry delay
  (0–86400 seconds), max 16 attempts before an unresolved job pauses.
- NFR-SCV-GHQ-003: local queue selection linear in bounded job count;
  no provider calls under the local SJ writer lease. Verify actual startup,
  warm request latency, peak RSS and persisted queue reload after a working
  installed runner is available.
