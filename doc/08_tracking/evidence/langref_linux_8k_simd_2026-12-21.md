# Engine2D 8K CPU runtime evidence, 2026-12-21

The single stock run exited 0 at 13:53:45 UTC. It used release source
`262ef8ec453d48ea6e6f51860a087cb3672fa236` (tree
`ccd76ce90d2d5914ae31f572965dcef4d47c86f5`) and Ubuntu Clang 18.1.3
(`1ubuntu1`) targeting `x86_64-pc-linux-gnu`. The host was WSL2 Linux
6.18.58.1 on an Intel Xeon E5-2673 v4 with AVX2 available and about
55.4 GiB of Linux memory available before the run. The stock runtime
reported 35 SIMD hits across all operations. That aggregate count does
not identify the ISA or instruction selection for each operation.

| C runtime workload, full coverage | p50 | p95 |
| --- | ---: | ---: |
| Fill | 47.687 ms | 48.807 ms |
| Copy | 37.017 ms | 37.798 ms |
| Image blend | 129.154 ms | 133.120 ms |
| Solid blend | 76.803 ms | 83.937 ms |
| Six-call sequence | 387.310 ms | 394.558 ms |

These seven samples used all 33,177,600 pixels. The harness emitted
aggregates only. Its p95 is the highest of the seven observations.
The harness returned
`engine2d_8k_active_damage_primitive_budget_met=false` and
`engine2d_8k_full_dynamic_frame_80fps_proven=false`. GNU time measured
7.14 s elapsed and 519,704 KiB peak RSS for the compile-and-run command.
The benchmark also reported 519,704 KiB peak RSS for its own process.
The separate scalar reference is outside this timing. Clang emitted a
`-Wdivision-by-zero` warning at the zero entry of the reciprocal-table
macro in `runtime_simd_dispatch.c:1367`. The stock command exited 0.

The scalar reference evaluated the solid source-over operation
(`0x804080c0` over `0xff102030`) to obtain `0xff285078` for each
destination pixel. Folding the boxed form of that reference pixel over
the full buffer produced checksum `6655426588272231299`, which matched
the native final buffer. Later operations overwrote the intermediate
fill, copy and image-blend buffers. The measurement covers native CPU
runtime calls and the final-buffer check. GPU execution, the Simple
application caller and 80 fps rendering remain separate gates.

## Replay

Run on a Linux x64 host with native SIMD, Clang 18, GNU time and a writable
executable scratch volume. From a checkout with the tested release Git
object, stage its inputs and run the stock harness once.

```sh
set -eu
rev=262ef8ec453d48ea6e6f51860a087cb3672fa236
run=$(mktemp -d /dev/shm/langref-8k-262ef8ec.XXXXXX)
mkdir "$run/source" "$run/out" "$run/tmp"
export TMPDIR="$run/tmp"
git archive "$rev" -- \
    scripts/check/check-engine2d-simd-8k-ops.shs \
    src/runtime/runtime.h \
    src/runtime/runtime_any_ops.h \
    src/runtime/runtime_fork.h \
    src/runtime/runtime_memtrack.h \
    src/runtime/runtime_nonnull.h \
    src/runtime/runtime_privdrop_v1.h \
    src/runtime/runtime_process_tree.h \
    src/runtime/runtime_retained_private_credential_v1.c \
    src/runtime/runtime_retained_private_credential_v1.h \
    src/runtime/runtime_simd_dispatch.c \
    src/runtime/runtime_simd_dispatch.h \
    src/runtime/runtime_string_ffi.h \
    src/runtime/runtime_thread.h \
    src/runtime/runtime_value.h \
    src/runtime/runtime_workspace_storage_v1.h \
    src/runtime/xray/xray_startup_owned_threads_v1.h \
    test/09_baselines/engine2d_simd/engine2d_simd_8k_ops_bench.c \
    test/09_baselines/engine2d_simd/engine2d_simd_blend_reference.h | tar -xf - -C "$run/source"
cc=/usr/lib/llvm-18/bin/clang
LC_ALL=C CC="$cc" BUILD_DIR="$run/out" \
    ENGINE2D_SIMD_8K_WIDTH=7680 ENGINE2D_SIMD_8K_HEIGHT=4320 \
    ENGINE2D_SIMD_8K_SAMPLES=7 ENGINE2D_SIMD_8K_ACTIVE_BASIS_POINTS=10000 \
    ENGINE2D_SIMD_8K_MODE=native \
    timeout -k 5 60 /usr/bin/time -v -o "$run/stock.time" \
    sh "$run/source/scripts/check/check-engine2d-simd-8k-ops.shs" \
    >"$run/stock.log" 2>&1
```

The recorded run used the stock 10,000-basis-point default. The replay
sets the supported variable explicitly. Run the separate scalar reference
with the checked-in reference header and compare its checksum. This
reference does not call the runtime dispatch or SIMD code.

```sh
cat >"$run/reference.c" <<'C'
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include "engine2d_simd_blend_reference.h"

int main(void) {
    const uint64_t pixels = UINT64_C(7680) * 4320;
    const uint32_t pixel = blend_ref_solid(UINT32_C(0x804080c0), UINT32_C(0xff102030));
    const uint64_t tagged_pixel = (uint64_t)pixel << 3;
    uint64_t checksum = UINT64_C(1469598103934665603);
    for (uint64_t index = 0; index < pixels; ++index) {
        checksum ^= tagged_pixel;
        checksum *= UINT64_C(1099511628211);
    }
    printf("reference_pixels=%" PRIu64 "\nreference_argb=%08" PRIx32
           "\nreference_final_checksum=%" PRIu64 "\n", pixels, pixel, checksum);
    return 0;
}
C
"$cc" -std=c99 -O2 -I "$run/source/test/09_baselines/engine2d_simd" \
    "$run/reference.c" -o "$run/out/reference"
"$run/out/reference" >"$run/reference.log"
expected=$(sed -n 's/^reference_final_checksum=//p' "$run/reference.log")
actual=$(sed -n 's/^engine2d_8k_checksum=//p' "$run/out/receipt.env")
test -n "$expected"
test "$actual" = "$expected"
grep -q '^engine2d_8k_native_simd_hits=[1-9][0-9]*$' "$run/out/receipt.env"
```

## Recorded identifiers

Local raw inputs, environment, logs and timing are retained under
`C:/dev/wt/langref-probes/engine2d-8k-262ef8ec`. SHA-256 records from
the run follow. Both executables and the two stock object files in
`retained-artifacts/` were checked against their hashes before and
after copying from tmpfs.

| Item | SHA-256 |
| --- | --- |
| Exact input archive | `8f931aaeda63d9df10f30fbc08c555d3819cb48ecc1ddeee37d589e8c6648876` |
| Clang | `8ef402d453d1ba4902e4ee0f0f847f6cfa01400c95aa43c24e97818b9c0e3f45` |
| System linker | `e9ceb054c12207970f2726dfc07e9a66b411602748628baf27399f02a9bbb31b` |
| Native benchmark executable | `13db43054a6f51069da4ec305d3799f279c5c0a3b18c228527a808ffbc47ee27` |
| Reference executable | `48f4832138c5c3bafb16916c78bdbbb52949a22e651772ce74b78a0542fbda3e` |
| Stock receipt | `26f0852ee670140e4707e2ed727e34b606ee78b88cc1da6bd9722f14ce0338d7` |
| Stock raw log | `312b20f2cc12158f78fef923a086e15f8d0bbf8ec9554f4980f46211e7a8d59a` |
| GNU time report | `1501659a6fcdfd998b3080d2933d4ac4d9f3b04508314b4d4aebf4f998027fe5` |
| Scalar reference output | `4f446c1433afb970f2f7054974ef2535ab357ee479808c903906c6cbe0a48e01` |

The reference compiler preflight first stopped before invoking the stock
harness because Clang could not write to its default temporary location.
The measured run used a fresh private `TMPDIR` under `/dev/shm`.
