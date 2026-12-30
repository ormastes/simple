# Linux C provider ABI lifetime and retained unload, 2026-12-21

The stock C gate completed once with exit 0 and empty stderr at
`210dc37137aad42fc4350efa57ee74f8224718b2`, tree
`40e1a676c039ad904b22da5cf5d1ef0743791323`. Ubuntu Clang 18.1.3
and GNU ld 2.42 built the fixture and production `runtime_native.c`
and `runtime_dynload.c` owners on WSL2 Linux 6.18.58.1. The host
target was `x86_64-pc-linux-gnu`.

The 12 stock processes emitted the following results. The DSOs
provided controlled Vulkan and CUDA fixtures so the checks could
exercise the production registry without a GPU device.

| Cases | Observed owner behavior |
| --- | --- |
| 1 generic lifetime | Authenticated the fixture DSO, refused unloading with retained resources, completed the wait exactly once, verified readback and released completion, resource and session before unload. |
| 1 CUDA mapping lifetime | Kept the mapping live with either of two independent leases, refused invalid release inputs, unloaded after both releases and rejected stale leases from the previous generation. |
| 5 CUDA context scope | Restored the prior context with exact owner-thread and stale-token checks, returned unavailable for absent scope or an unavailable driver, then released cleanly, and retained ownership after uncertain enter or leave. |
| 5 CUDA detached context | Restored context and destroyed it once in the supported case, retained ownership for uncertain creation or destruction and wrong prior context, and returned unavailable and released cleanly when the raw interface was incomplete. |

GNU time measured 3.64 s wall time and 117,044 KiB peak RSS for
the stock compile and test command. The stock cleanup hook removed
the compiled test binaries, fixture DSOs and objects. The private
scratch inventory was empty after exit. Binary hashes are therefore
absent from this receipt. The phase covers actual C registry
retirement and mapping leases with test providers. It leaves
physical device execution, end-to-end Simple module rollback and
reclamation of successful generic exact snapshot descriptors open.

## Replay

Use a clean checkout at the tested release revision and the
specified installed toolchain. The recorded replay used a Git
archive containing the 84 exact fixture, runtime and host-helper
inputs listed in `source-blobs.txt`.

```sh
set -eu
test "$(git rev-parse HEAD)" = 210dc37137aad42fc4350efa57ee74f8224718b2
test -z "$(git status --porcelain --untracked-files=no)"
run=$(mktemp -d /dev/shm/langref-provider-abi.XXXXXX)
mkdir "$run/tmp"
LC_ALL=C PATH=/usr/bin:/bin TMPDIR="$run/tmp" CC=/usr/lib/llvm-18/bin/clang \
    timeout -k 5 120 /usr/bin/time -v -o "$run/stock.time" \
    sh scripts/check/check-gpu-provider-abi-lifetime-v1.shs \
    >"$run/stock.stdout.log" 2>"$run/stock.stderr.log"
test "$(grep -c '^gpu_provider_abi_lifetime_v1=pass ' "$run/stock.stdout.log")" -eq 12
```

## Recorded identifiers

The source archive, Git blob inventory, WSL and tool provenance,
stock stdout and stderr, the 12 case markers and timing are
retained under `C:/dev/wt/langref-probes/gpu-provider-lifetime-210dc371`.

| Item | SHA-256 |
| --- | --- |
| Clang 18 | `8ef402d453d1ba4902e4ee0f0f847f6cfa01400c95aa43c24e97818b9c0e3f45` |
| GNU ld | `e9ceb054c12207970f2726dfc07e9a66b411602748628baf27399f02a9bbb31b` |
| `source.tar` | `a7750893b34a94e932a0d8ba890b44230117f98920387b932cd7c438293581e0` |
| `source-blobs.txt` | `afcaf35ea25c67e450ddb92c8f86daed109f37d384240bd8e0112711ead38072` |
| `stock.stdout.log` | `32707cf7c760c91cd6d66644989c19b2eead61a4bd591eafb2a0899f774c0375` |
| `stock.time` | `e4fe0a89dbc205a8d4f90a2138c9fb684e010d6a65076545274118185419e442` |
| `raw.sha256` | `a8bbca54475618806b543764765dd5b19015de5a1f173d02e87fa6fc148e8a5e` |
