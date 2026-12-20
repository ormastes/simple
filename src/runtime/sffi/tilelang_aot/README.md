# Offline CUDA Tile AOT producers

The configured CUDA application selects `processing_cuda_signed_required` in
`config/var.sdn` and uses the existing signed Tile deployment intake. The
separate `processing_live_signed_tile` profile exercises CPU, Vulkan and the
signed CUDA service through the existing cutover fixture. Both use the
versioned Tile ABI for plain GEMM and GEMM+ReLU. The deployed child must satisfy
its signed provider identity, artifact digest, ABI registry and verification
report. Pass a child through the existing intake and keep the application
source independent of the producer.

Use Linux AArch64, the locally provisioned CUDA Toolkit 13.0.88, and distinct
new output directories. These build commands use existing toolkit inputs.
They require no local GPU for code generation or host ABI inspection.

| Child identity used by the signed fixture | Builder and pinned inputs | Executable scope |
|---|---|---|
| `test.tile-aot.tilelang` | `scripts/check/build-tilelang-aot-provider.shs ISOLATED_PYTHON CUDA_ROOT NEW_OUTPUT`. See the offline wheel lock below. | Positive compact row-major shapes through SM121 with the signed finite exact-integral, zero-workspace contract. |
| `test.tile-aot.cutlass` | `sh scripts/build/build_simple_cutlass_aot.shs --sffi-provider-relu CUTLASS_CHECKOUT CUDA_ROOT NEW_OUTPUT`. The local CUTLASS commit, include tree, compiler tools, source files and expected output are pinned in the builder. | Positive compact row-major shapes through SM121 with that producer's signed numerical contract. |
| `test.tile-aot.cute` | `bash src/runtime/sffi/cute_aot/build_fixed_cute_aot.sh CUDA_ROOT PLAIN_CUBIN RELU_CUBIN NEW_OUTPUT`. Supply the two retained CuTe artifacts whose digests and entry points are pinned in the builder. | Compact `5×3×1` on SM121a. The builder checks the embedded cubins byte for byte. |
| `test.tile-aot.cute` | Use the same CuTe command with `--static-runtime` before the positional arguments. This image statically links a private CUDART while retaining the CUDA driver dependency. | The same exact CuTe operation with a distinct artifact and signed dependency inventory. |

Use the original toolkit spelling `/usr/local/cuda` for the pinned CUTLASS
recipe on the qualification host. With `/usr/local/cuda-13.0`, NVCC builds
an image whose digest the recipe rejects, even though the two paths
resolve to the same tools. The recipe publishes only the pinned digest.

For TileLang, prepopulate a local wheelhouse with the filenames in
[wheelhouse.sha256](wheelhouse.sha256). With Bash, install exactly those
files into a fresh CPython 3.12 environment and pass its interpreter to
the existing builder.

```bash
repo=$(pwd)
python3.12 -m venv "$build_inputs/tilelang-python"
python="$build_inputs/tilelang-python/bin/python"
(
    cd "$wheelhouse"
    sha256sum --strict --check "$repo/src/runtime/sffi/tilelang_aot/wheelhouse.sha256"
    mapfile -t wheels < <(cut -d ' ' -f 3- "$repo/src/runtime/sffi/tilelang_aot/wheelhouse.sha256")
    "$python" -m pip install --no-index --no-deps --disable-pip-version-check -- "${wheels[@]}"
)
bash scripts/check/build-tilelang-aot-provider.shs "$python" "$cuda_root" "$output"
```

The TileLang builder emits generated sources, a shared library, and their
hashes. Its qualified child digest is
`37b19981ad57b76dfe8df692b40644a6e5e5c75eb39cc5849d5a9393e20bba6a`.
The signed fixture's `prepare_signed_run.sh` uses `--tilelang`,
`--cute`, or its default CUTLASS selector and expects the existing signed
intake bundle. A build or host ABI probe does not create that bundle.
Keep the child's signed report and dependency inventory with its image.
A child with different bytes requires its own evidence and signature.

The direct host fixture validates TileLang's real wrapper with mocked CUDA
calls. Device correctness, signed admission, and the latency comparison
each have their own evidence.
