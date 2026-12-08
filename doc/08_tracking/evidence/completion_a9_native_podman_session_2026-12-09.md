# A9 Linux rootless Podman session observation — 2026-12-09

Scope: the existing grant-free local session owner in `std.nogc_sync_mut.container_session.podman_session_v1`, not a signed controller dispatch or an installed orchestrator. The direct native fixture constructs the provider argv, invokes the real host runner, and reaps by the inspected instance label and full container identity. It adds only `--pull=never` to the local engine invocation; network is `none`, no host mounts, and an engine-side lifetime bound applies. No external image fetch or remote workload was used.

Source `8471f11731d75a3792d1ceefd565d10c3daeb26c`; admitted Stage2 compiler SHA-256 `11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`; Linux x86-64, rootless Podman 5.7.0, systemd cgroup manager. Local BusyBox image identity `sha256:b116e155074440ffd9e449559433feb4cd2341eb3554b1da1c638c976e56451d`. Direct native entry `test/fixtures/container/podman_session_native/main.spl`, build exit 0, binary SHA-256 `bc2931ce5d38dfa9e248d0d27c33bcb4f13c8f201ca59d0ceb729b43136b44d5`. Build log SHA-256 `c1d9ecbcefe6026746e1a6a27802a18cd9f9970fe48f7f52c60ce87edc18607b`.

An independent host observer verified each unique fixture name was absent before launch, inspected an actual running container with the exact instance label and network mode, waited for the native probe and confirmed engine-reported absence. Both probe exits were 0; independent harness exit 0. No emergency cleanup was required.

| Case | Live full container identity | Actual native result | Independent absence |
|---|---|---|---|
| Normal, bounded 8-second sleep | `73fa42a8eeb2d1db3f6b023c297862668ad1b972d2e631093201d488b5ca10d4` | `SESSION mode=normal exit=0 reaped=true` | `podman container exists` exit 1 |
| 30-second sleep, client bound 3 s / engine bound 15 s | `77d6c7633f2d31d8d0eb4fb5ce0c3ac2b9a4af00236e748c4c47a14892d98c73` | `SESSION mode=timeout exit=-1 reaped=true` | `podman container exists` exit 1 |

Observation fields were `ID|Running|instance-label|NetworkMode`:
- Normal: `73fa42a8eeb2d1db3f6b023c297862668ad1b972d2e631093201d488b5ca10d4|true|simple-a9-normal-b892054df50c484298489c284747107a|none`
- Timeout: `77d6c7633f2d31d8d0eb4fb5ce0c3ac2b9a4af00236e748c4c47a14892d98c73|true|simple-a9-timeout-8b9e194fe9c9476cbf009592bae3942b|none`

Log SHA-256: normal probe `b37b61b48ebd96a5499fb3eaed7bff8ab344ae09545566773aa26cfc4baa55f0`, normal live inspection `478009b5d90c84a2ec48dc00bc513e4c6cbc35031906f1fe9c2d94dfa4bb2558`; timeout probe `215331f12f904c07075610e4f61a6549e2f38603379d0bbe976c89df46f1083d`, timeout live inspection `36b62abda56c9c9a009ff928b6c93569cef2e7b12b1e7a874e77b5c9407507bd`.

The successful observation proves actual local session launch and confirmed absence, using the existing instance-bound reaper; the normal engine may already have removed the container. The subsequent review tightened the fixture timeout predicate from any nonzero exit to the observed runner sentinel -1. The retained execution at the cited source already measured -1, and independent live inspection established an actual launch; the tightened predicate itself has not been rebuilt. It does not qualify the signed Linux OCI runtime provider, host enrollment/reservation, persistent controller journal, web/CLI parity, rollout/reconcile after server restart, drift/rollback, Windows Docker, or an installed SDK.
