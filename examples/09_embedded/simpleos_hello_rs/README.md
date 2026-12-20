# hello_rs — SimpleOS Cargo smoke fixture

This freestanding Rust program defines an x86-64 ELF entry point and a
panic handler. Both loop forever. The smoke test inspects the binary without
running it.

## Build

Use nightly Cargo with the matching rust-src component, Clang and LLD.
Set SIMPLEOS_SYSROOT to an absolute path containing lib/libsimpleos_c.a.
The offline configuration uses the repository vendor directory by default.
If it lacks dependencies from the nightly standard library lockfile, set
SIMPLEOS_RUST_VENDOR to an absolute path to a matching Cargo vendor tree.
To prepare that tree on a connected host, run the following outside the
repository with the same nightly toolchain.

    cargo vendor --locked --manifest-path "$(rustc --print sysroot)/lib/rustlib/src/rust/library/Cargo.toml" "$SIMPLEOS_RUST_VENDOR"

Run from the repository root with that vendor tree.

    cd examples/09_embedded/simpleos_hello_rs
    cargo rustc --locked --release --config "source.vendored-sources.directory='$SIMPLEOS_RUST_VENDOR'" -- "-Lnative=$SIMPLEOS_SYSROOT/lib"

Omit the --config argument to use the repository vendor directory.
The output is target/x86_64-unknown-simpleos/release/hello_rs.

## Integration test

Run test/02_integration/os/port/rust/smoke_rustc_spec.spl from the repository
root. It builds in a fresh temporary directory and checks ELF magic, class,
endianness, executable type and architecture. The build case skips if the
sysroot is unset or RUST_BUILD_DRY_RUN=1. The separate forked compiler check
requires RUST_SRC/bin/rustc.
