# Native FAT image builder

Run `bin/simple test test/03_system/os/port/disk_image_native_spec.spl` on
Unix with LLVM and `od` available. Set `SIMPLE_BIN` to select the compiler.

REQ-SSPEC-SYSTEM covers the executable build and output of
`test/fixtures/compiler/disk_image_native_entry.spl`. The fixture imports
the real disk-image builder. The test uses one LLVM thread and the default
hosted runtime, with stub fallback disabled.

1. Copy the fixture into a fresh build directory and compile it.
2. Execute the binary there and require a successful exit with `IMAGE_OK`.
3. Check the 1 MiB length and boot signature. The two FAT headers must agree
   on reserved entries and on the end markers for clusters 2 and 3.
4. Verify the root entry for `HELLO.TXT`, including its file attribute,
   first cluster and two-byte length. Cluster 3 must begin with `Hi`.

This focused regression covers the flat payload. It does not test the
multi-worker compiler launch, mounting the image or booting a guest.
