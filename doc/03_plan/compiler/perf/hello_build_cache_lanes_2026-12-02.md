# Direct Hello build cache lanes

## Contract

The existing cross-language compile profile retains its default empty-main, warm tool/OS, unique-output-path matrix. Its new Hello work mode checks exact 12-byte LF stdout and empty stderr. The opt-in direct cache-lane campaign measures only compiler process launch to completed compile; source generation, Git sealing, artifact cleanup, output verification and receipt writing occur outside timing. It uses the same existing Stage 3/4 provenance admission before and after measurement and tool identities. There is no substitute compiler or seed fallback.

Use the frozen producer source root if the harness revision is newer than the compiler's source. The provenance validator still verifies the exact producer root, not the harness checkout. For example (Git Bash on Windows):

```sh
SIMPLE_COMPILER=/path/to/admitted/simple.exe \
SIMPLE_COMPILER_PROVENANCE=/path/to/verified/provenance.env \
SIMPLE_COMPILER_SOURCE_ROOT=/path/to/frozen/producer/source \
CC=/path/to/x86_64-w64-mingw32-clang.exe \
GO=/path/to/go.exe \
sh scripts/check/profile-cross-language-compile.shs --cache-lanes \
    --simple-backend llvm --simple-target x86_64-pc-windows-gnu \
    --runs 9 --warmups 2
```

The choice of backend and target is explicit in this lane. Native Simple command uses one-binary/core-C-bootstrap runtime, two threads, entry-closure source admission and a private project cache. C uses O2 and binary stdout on Windows; Go uses the normal build command with local toolchain, two GOMAXPROCS, a campaign-local shared Go cache and a unique source comment per project. Dependency-cache prepopulation is attempted with checked warmup projects. Go action-hit or miss is not directly inferred. Use a separate default/runtime-family lane if the default release composition differs.

| Lane | Boundary |
|---|---|
| cold_project | Fresh project, separate cache/output; unique source digest, shared dependency cache after warmups. A Simple exact final artifact restore marker is rejected on this lane. |
| warm_unchanged | Same project and source identity, previous output removed outside timing; exact restore marker recorded only if observed and retained artifact digest equals prior digest. |
| changed_input | Same project, source updated to Hello Edited and sealed before timing, output absent; exact changed stdout required; an exact restore marker is rejected. |

Direct compiler peak working set on Windows is queried using the retained child handle. It is not descendant-tree memory or private commit. Unavailable collectors are explicitly unavailable. Small-sample p95 is descriptive only. SDN tables are the default raw receipt; commands contain ordinal argument rows and all successful app artifacts are retained with their SHA-256. Use --cache-json only for an explicit interoperability export. Application output is validated independently of compile timing.

## Acceptance and current evidence

- TDD shell output contract: expected initial red for missing helper, then 9 exact output controls passed.
- TDD direct cache contract: expected initial red for missing helper, then actual direct-process controls passed, including changed source identity/output rejection. SDN output and optional JSON export have independent controls.
- Native C integration smoke: the opt-in lane actually ran warmup plus 3 rounds of fresh, unchanged and changed Windows C builds. All 10 outputs passed exact validation and direct process peak working-set collection. Simple and Go were unavailable deliberately in that smoke; host contention invalidates its performance use.
- Source-exact C retained-artifact controls: one actual compile in each lane, exact changed/unchanged output and copied artifact hash verified. These controls are not performance qualification.
- Integrated SSpec execution and the actual current-source Simple/C/Go measurements require the admitted host compiler and normal benchmark load. No measured C/Go parity claim is made.

The user-requested top-20 per-file profiling remains a separate diagnostic campaign using the existing native worker proof and ranking command (SIMPLE_COMPILER_PHASE_PROFILE=1, SIMPLE_FILE_WORKER_BATCH=1), never the normal direct Hello timing.

Post-measurement canonical Stage 3/4 verification must pass before publishing timings or ratios. No measured lanes is unavailable (exit 2); peer-only verified controls remain explicitly partial.

- [ ] Record an admitted Stage 3/4 run of the fresh-app target with immutable runtime objects and a maximum compile-and-link duration of 500 ms. Retain the raw per-build evidence.
