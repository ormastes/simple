# Detached CUDA provider image check

On Linux with a real CUDA driver, run this from the repository using a trusted CUDA-enabled static runtime archive, its independently supplied SHA-256, and a new output directory.

```sh
sh tools/check/cuda-detached/check.sh "$CUDA_RUNTIME_ARCHIVE" "$CUDA_RUNTIME_SHA256" /tmp/cuda-detached-check
```

The fixture links the existing bitmap ABI v1 table and detached CUDA exports into one image. It records the source revision of the check, archive digest, dynamic dependencies, exported symbols and lifecycle output. Record the archive's own build revision separately. This image links the installed CUDA driver at load time. Use it only in the explicit hardware lane. The default bitmap provider loads its driver on demand.

The probe requires an authenticated bitmap provider identity and generation, a positive native device identity, successful detached context creation, refusal to release the active mapping, scope entry/exit, confirmed context destruction and final mapping release. It exits on any failure. Its process boundary contains an uncertain teardown during the check. It provides no codec execution or throughput result.

## ProRes weighted DC hardware pilot

After the lifecycle check, compile the Simple entry point and run it with that same authenticated provider. Use a deployment-provided digest for the exact image; a freshly computed hash alone does not establish its origin.

```sh
"$COMPILER" native-build --source src/lib --source tools/check/cuda-detached/codec \
  --entry-closure --entry tools/check/cuda-detached/codec/weighted_dc.spl \
  --output /tmp/prores-detached-dc
SIMPLE_CUDA_PROVIDER_PATH="$CUDA_PROVIDER_IMAGE" SIMPLE_CUDA_PROVIDER_SHA256="$CUDA_PROVIDER_SHA256" \
  timeout 45 /tmp/prores-detached-dc
```

The one-shot child uploads every signed 16-bit weighted DC input and a repeated value for the partial workgroup. Its Simple entry point loads PTX, launches on the detached provider context, synchronizes, reads the 10-bit samples back and checks scalar results and six independently decoded FFmpeg pixels. Success requires confirmed scope exit, context destruction and mapping release. On an ambiguous native outcome the child reports the stage and owner identifiers and exits with a failure; host staging and the mapping stay live until process exit. There is no in-process recovery or default codec routing in this pilot.
