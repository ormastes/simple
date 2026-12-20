# MC/DC runtime decision ID collision blocks the native Caret SSH system spec

Status **OPEN**. Observed on Linux AArch64 on 2026-11-29 with the admitted
Stage 2 self-hosted compiler and LLVM.

The configured SSH SSpec cleared the normal cover admission check after
[#12571](https://github.com/ormastes/simple/pull/12571). The whole-program
native build parsed and froze all 882 sources, recorded zero entry-closure
errors, then exited 1 before HIR, linking, or test execution.

```text
[phase2] entry-closure verdict error_count=0 errors_len=0
[compile-error] MC/DC runtime decision ID collision: 283459633
error: focused native-build: MC/DC runtime decision ID collision: 283459633
```

The runtime ID masks the path-and-source-offset hash to 31 bits.
The compiler inventory rejects an existing runtime ID when its stored
semantic ID differs from the next decision's semantic ID. The recorded
diagnostic identifies the runtime ID. The two authored sites still need
identification. [Runtime ID model](../../../src/lib/common/mcdc/model.spl) ·
[Inventory check](../../../src/compiler/10.frontend/core/ast_coverage_inventory.spl)

## Repair

The two authored decisions with the old ID were byte offset 15441 in
`src/lib/common/json/tokenizer.spl` and 34185 in
`src/lib/nogc_sync_mut/orchestration/host_service_domain_v3.spl`.
The shared compiler and probe identity now uses 60 bits of FNV-1a over
separately framed authored and synthetic keys. Semantic IDs remain stable.
The inventory reports both semantic sites if it detects a collision.
The shared native test cache uses a new key epoch for executables and
their obligation manifests.

The focused ARM64 regression exercised the real hash and returned
832613895388771055 and 1074783417932835601 for the two authored sites.
The native compiler inventory fixture also admitted both records and
emitted separate obligation rows. The live SSH spec still needs a rebuilt self-hosted producer and a
working orchestrator gateway.

## Frozen inputs

The worktree used release commit
`286892ef261aca89f0751d6247050a944fe6cf8c` with the coverage annotations
from `112e4a3a7ea26de0597488fec48130db43732e1b`.

| Input | SHA-256 |
| --- | --- |
| Admitted Stage 2 compiler used for the failing build | `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0` |
| Stage 2 compiler source snapshot | `10b5ed1967b52bb1e50d68ba9a3148b94a4d1626b2b9db7e64dec5b85300ad36` |
| Stage 2 runtime snapshot | `0a9fc49da85c4ba7fdd4aea05ba4661c489f05fc236b83738149ca9a0d128548` |
| Stage 2 tool authority | `79491820a97ee3d21a3d6083fcde40feecaa0257fbca686eae8871be48381f16` |
| Standalone runner used to stage the wrapper | `bdca28962bcf9c46981d3d5d925aca0fe02118142408315aa512698f4d407914` |
| Annotated `caret_configured_ssh_gateway_spec.spl` | `055fd01d95d75335ada5bacc1244ece3e05371671fa0e085ed0dde7f98b59b94` |
| Runner-generated `entry.spl` used unchanged | `fb329d86b8ec2463500d2b9cd19ecfa540af8715ba64e4cd0f26be3b11911e47` |
| Failing compiler log | `198743fad5a82e5d6cbe97b6b0bb798bfed9560c392f597d76c86632fc2657e8` |

## Smallest verified reproducer

From the frozen worktree, replay this compile on the retained generated
wrapper. This reproduction ends before any SSH fixture is needed.

```sh
entry=/home/yoon/dev/simple-orch-live-sspec-arm-20261129/test/native-generated--5cfb3ba75630/entry.spl
compiler=/home/yoon/dev/p3p3-lane-20261128/s2/simple
out=/tmp/orch-arm-live-stage2-whole.ALDAz6

env SIMPLE_BOOTSTRAP=1 SIMPLE_BOOTSTRAP_STAGE3=1 SIMPLE_BOOTSTRAP_STAGE4=0 \
    SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 SIMPLE_MIR_SHARDING=1 \
    SIMPLE_CACHE_SCOPE=orch-live-caret-sspec-stage2-whole-arm \
    SIMPLE_MCDC_MODE=on SIMPLE_DUMP_COMPILE_ERRORS=1 SIMPLE_TRACE_PHASE2=1 \
    SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_NO_BOOTSTRAP_DELEGATE=1 TMPDIR="$out" \
    systemd-run --user --scope -q -p MemoryMax=12G \
    timeout --kill-after=5s 1500 "$compiler" native-build --mode dynload \
    --backend llvm --entry-closure --entry "$entry" \
    --runtime-bundle core-c-bootstrap --threads=2 \
    --cache-dir /tmp/orch-arm-live-stage2-spec.rnYORa/cache -o "$out/spec"
```

[Stage 2 admission receipt](/home/yoon/dev/p3p3-lane-20261128/s2/admission.env) ·
[Retained wrapper](/home/yoon/dev/simple-orch-live-sspec-arm-20261129/test/native-generated--5cfb3ba75630/entry.spl) ·
[Compiler command](/tmp/orch-arm-live-stage2-whole.ALDAz6/command.txt) ·
[Compiler log](/tmp/orch-arm-live-stage2-whole.ALDAz6/native-build.log) ·
[Wrapper staging log](/tmp/orch-arm-frozen-spec.ybKr8m/runner-staging.log)

## Native unit control

The frozen `server_ssh_v1_spec.spl` at
`f5433f1f6e62a108b0d8521ac9fb0136961dcb0e` compiled with MC/DC on through
the self-hosted Phase 3a diagnostic route. The binary SHA-256 was
`6e98f492f9a4c58fd7ad7f419b5bba8dfb944fbf19d45be910a071b23fde5fc9`.
It used the compiler's 323,085-byte obligation manifest and ran all 14
cases successfully. The native completion receipt recorded exit status 0.
The live Caret SSH system spec executed zero cases.

[Unit build and manifest log](/tmp/orch-selfhosted-mcdc-on.y16RF2/native-build.log) ·
[Unit execution log](/tmp/orch-selfhosted-mcdc-on.y16RF2/native-test.log) ·
[Native completion receipt](/tmp/orch-selfhosted-mcdc-on.y16RF2/server-ssh-evidence.complete)
