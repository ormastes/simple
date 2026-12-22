# ARM64 string ownership forward port

Target [ormastes/simple-os](https://github.com/ormastes/simple-os). The
standalone port is pending. Move the ARM64 allocation header, constructor and
container changes together. Remove the duplicate fs-exec release shim in the
same change. Preserve the 16-byte string layout and the signed 64-bit release
result. Run the runtime symbol check and QEMU lifetime fixture, then link the
network and fs-exec guests with the production freestanding guard enabled.
