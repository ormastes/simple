# Detached CUDA provider image check

On Linux with a real CUDA driver, run this from the repository using a trusted CUDA-enabled static runtime archive, its independently supplied SHA-256, and a new output directory.

```sh
sh tools/check/cuda-detached/check.sh "$CUDA_RUNTIME_ARCHIVE" "$CUDA_RUNTIME_SHA256" /tmp/cuda-detached-check
```

The fixture links the existing bitmap ABI v1 table and detached CUDA exports into one image. It records the source revision of the check, archive digest, dynamic dependencies, exported symbols and lifecycle output. Record the archive's own build revision separately. This image links the installed CUDA driver at load time. Use it only in the explicit hardware lane. The default bitmap provider loads its driver on demand.

The probe requires an authenticated bitmap provider identity and generation, a positive native device identity, successful detached context creation, refusal to release the active mapping, scope entry/exit, confirmed context destruction and final mapping release. It exits on any failure. Its process boundary contains an uncertain teardown during the check. It provides no codec execution or throughput result.
