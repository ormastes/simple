# Optional prepared cuBLAS Tile child

Build the Linux AArch64 CUDA 13.0 artifact offline from the repository root.

```sh
sh src/runtime/sffi/cublas_tile_aot/build_simple_cublas_tile_aot.shs /tmp/simple-cublas-tile
```

The output directory must be new. The recipe records the compiler version and
exact argument vector, hashes the direct source, ABI, toolchain, and dependency
inputs, and verifies the SONAME, versioned exports, and direct dependencies.
It links the specified CUDA SDK and driver files by absolute path and rejects
embedded runtime search paths. The deployment environment must admit and
resolve the measured CUDA library closure separately. Set
`CUDA_TOOLKIT_TARGET` and `CUDA_DRIVER_LIBRARY` to absolute paths to select a
different CUDA 13.0 installation or driver. `CXX` defaults to `clang++`.

Run the same command with a second new output directory and compare the two
`libsimple_cublas_tile_aot.so` files with `cmp`. Artifact bytes are qualified for
the exact recorded inputs. Reproducibility alone does not admit, sign, or
qualify the child on a device.

The prepared child owns a private 32 MiB workspace for plain GEMM. Its ABI
reports caller workspace as zero. Keep the image, original context and stream,
input/output allocations, and graph state pinned through their last use.
Prepare and retire require an idle stream outside capture. A nonzero retire
result retains the route. Captured submissions use the optional versioned
`rt_tile_aot_executor_begin_capture_v1` on an idle explicit stream. It binds
the capture ID to the already verified context and stream. The caller ends
capture and destroys all graph uses before retiring the plan. Active capture
or outstanding stream work can be resolved before retrying. If the original
owner starts retirement outside capture while work is pending, the plan stops
accepting more submissions until retirement succeeds. Ambiguous vendor teardown
errors keep the child and
remaining resources pinned, with the original raw error reported again.

## Hosted lifecycle test

The runner builds the exact native DSO twice, compares the bytes, and checks
that the host interposer covers every imported CUDA and cuBLAS entry. It
verifies plain launch, capture cleanup, partial-prepare rollback, and ReLU
descriptor and teardown behavior in separate processes. The ReLU launch is
mocked, so this establishes host ABI behavior only.

```sh
sh test/03_system/feature/processing/fixtures/run_cublas_tile_aot_lifetime_host.shs   /tmp/simple-cublas-tile-host-qualification [EXPECTED_CHILD_SHA256]
```

Replace the optional argument with a previously qualified image SHA-256 when
checking identity against device evidence. The new output directory retains
both builds, individual case logs, hashes and a qualification receipt.
