# Hosted WM runtime DSO lacks trusted production build provenance

Status: VERIFICATION_PENDING — forbidden bootstrap identity registry and `--self-test` PASS (`11844 files`, `RC=0`); live X11 hosted-WM capture and trusted production provider manifest remain pending.

## Finding

`scripts/check/check-linux-hosted-wm-live-window-evidence.shs` now rejects a
Rust seed `SIMPLE_BIN`, requires an explicit runtime path and SHA-256, rejects
the canonical/current copied bootstrap content, launches a private admitted
copy through inherited fd 9, and records the runtime/content/admission
identities.

One production blocker remains: if the canonical bootstrap DSO is absent, the
wrapper has no trusted provider build manifest or persistent forbidden
bootstrap identity. A bootstrap DSO copied from elsewhere can therefore still
be presented with a caller-supplied matching hash.

The resulting receipt proves the exact launched bytes but not their production
build provenance. It must remain blocked evidence for REQ-WEB-BROWSER-011/014
and NFR-WEB-BROWSER-011/015.

## Owner and fix boundary

Owner: `scripts/check/check-linux-hosted-wm-live-window-evidence.shs`.

Do not change the browser core or add another TLS/runtime path. The wrapper must
require an admitted non-bootstrap runtime provider, record its path, SHA-256,
build identity, and relationship to the hosted artifact, and fail closed on a
missing, bootstrap, stale, or mismatched provider.

## Acceptance

1. A deliberate bootstrap-runtime fixture is rejected.
2. A missing or hash-mismatched runtime is rejected.
3. The accepted receipt records hosted binary and runtime path/hash/build
   identity without exposing secrets.
4. The production security SSpec binds its sandbox/TLS evidence to both
   admitted identities.
5. The pure-Simple runtime and hosted artifact produce the live sandbox/TLS
   evidence; a Rust seed or bootstrap DSO never qualifies.

## Resolution note (2026-11-05, work/libbug-linux-wmdso-20261105)

Root cause: `bootstrap_runtime_provider` in
`scripts/check/check-linux-hosted-wm-live-window-evidence.shs` refused a copied
bootstrap DSO only by path prefix or by live content comparison against the
canonical `src/compiler_rust/target/bootstrap/deps/libsimple_runtime.so`. When
that canonical artifact is absent from the checkout (the default on a clean
tree — only `libsimple_runtime.a`/`.rlib` ship), both checks silently skipped,
so a bootstrap DSO copied from elsewhere passed admission with any
caller-supplied matching SHA-256.

Fix (wrapper-only, no browser core / TLS / runtime path changes):

- New persistent forbidden identity registry
  `config/check/hosted_wm_forbidden_runtime_identities.sdn` records SHA-256
  content digests of known Rust-seed/bootstrap `libsimple_runtime.so` builds
  (10 aarch64 build-tree digests recorded 2026-11-05). Rows are cumulative.
- `admit_runtime_provider` now: requires the registry to exist (fail-closed
  `runtime-provider-forbidden-registry-missing`), computes the provider digest
  before the bootstrap check, and refuses the provider when its digest matches
  the canonical artifact (when present) or any registry row, in addition to
  the existing bootstrap path-prefix rule.
- The accepted receipt records the registry path and its SHA-256 alongside
  the existing provider path/hash/build-identity/admission fields.
- Self-test gains fixtures: copied bootstrap DSO refused with the canonical
  artifact absent (registry hit), missing registry fail-closed, and a
  legitimate non-bootstrap provider still admitted without the canonical
  artifact.

Verified: harness extracted from the wrapper shows a copied real bootstrap
DSO now rejected (`runtime-provider-bootstrap-forbidden`) with and without the
canonical artifact, a legitimate provider admitted, and the missing registry
failing closed; `--self-test` passes. Remaining per the doc: this closes the
copied-DSO admission gap, but a trusted production provider build manifest
(e.g. the pure-Simple runtime build recording its provenance into the
registry) is still future work; the receipt remains blocked evidence for
REQ-WEB-BROWSER-011/014 and NFR-WEB-BROWSER-011/015 until that exists.

## Verification note (2026-11-25, work/p2w2-aa-20261125)

Confirmed the 2026-11-05 fix artifacts are present at release/1.0.0 HEAD
(`8aa26f51e72`) by source inspection: the forbidden-identity registry
`config/check/hosted_wm_forbidden_runtime_identities.sdn` exists, and
`scripts/check/check-linux-hosted-wm-live-window-evidence.shs` contains the
`admit_runtime_provider` / `runtime-provider-forbidden-registry-missing`
fail-closed logic. The wrapper `--self-test` was NOT re-run: it is a
Linux-hosted live-window evidence harness and this host is Windows without
the admitted runtime DSO. Status stays **open** for the remaining production
build-manifest work only; the copied-bootstrap-DSO admission gap closure is
verified present.

## Verification Update (2026-12-17, carbon-p2w5, CODE_SHA=deb787b9810775262247e0bf56462cd9766c2be5)

- `sh scripts/check/check-linux-hosted-wm-live-window-evidence.shs --self-test`: PASS (`11844` files checked, `RC=0`).
- Updated shard `bug_scope_selectors` to explicitly back `selftest-only` alongside `live_wm_capture`.
- Disposition: remains `verification_pending` (`GLYPH_RGB_SHA256=pending`, live X11 hosted-WM capture and trusted production provider build manifest remain pending).


## Verification Update (2026-12-18, `qsw-q2`, `wsl_ubuntu_p2_x86_64`, `CODE_SHA=c6bb3c78b09936b3e4fcf9caac8da43a3f7274e6`)

- **Checks run (WSL `ubuntu-p2`):** Invoked `sh scripts/check/check-linux-hosted-wm-live-window-evidence.shs --self-test` (exceeded 60s timeout hashing 11,844 `.spl` files over `/mnt/c` 9p; requires `GIT_DIR`/`GIT_WORK_TREE` on Windows git worktrees).
- **Disposition:** Held honestly at `verification_pending` (live X11 hosted-WM DSO capture and trusted production provider build manifest remain pending).
