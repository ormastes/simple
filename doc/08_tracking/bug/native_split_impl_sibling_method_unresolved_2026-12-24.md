# native-build: a type's own file cannot call a method whose `impl` is in a sibling file

- Status: open

## Summary

A class may have its `impl` split over several files. When file A declares the
class and calls `self.m()`, and `m` is in an `impl` in file B that imports A,
`native-build` rejects A unless A also imports B. That import is circular. It
makes no difference that B is part of the build: the entry file imports it.

Not the closed Gap 2 of the related 2026-07-17 record: there the type and its
methods are in one file and the caller imports only the type.

## Reproducer

`src/os/core_a.spl`

    class SplitBox:
        n: i64

    impl SplitBox:
        fn twice() -> i64:
            self.base_value() * 2

`src/os/ext_a.spl`

    use os.core_a.{SplitBox}

    impl SplitBox:
        fn base_value() -> i64:
            self.n + 1

Entry file

    use os.core_a.{SplitBox}
    use os.ext_a.*

    fn main():
        val b = SplitBox(n: 20)
        print "twice={b.twice()} base={b.base_value()}"

Build: `simple native-build --source src --entry <entry> --entry-closure --backend=llvm --threads 2 --mode dynload --output <out>`

## Observed

    MIR lowering error: unresolved method call: base_value route=runtime-fallback
    key=os.core_a.SplitBox::base_value owner=os.core_a.SplitBox
    struct_method_syms=no record_instance_method=n/a lookup_method_in_type=no

The owner type is found; only the method is missing. Build exit code 1.

## Expected

`twice=42 base=21`, or a diagnostic that names the file holding the method and
the import to add.

## Workaround, tested

`use os.ext_a.{}` in core_a.spl loads the sibling without importing names. The
build passes and the program prints `twice=42 base=21`. `use os.ext_a.*` also works.

## Impact

The hosted window manager build failed in browser_session.spl (45 fatal errors)
and browser_session_runtime.spl (8) for this reason. The workaround makes every
importer of browser_session load both large siblings.

## Not checked

- The compiler location of the fix. The related path above is only where the
  message is printed.
- The interpreter, and any compiler other than the Stage 2 binary used here
  (sha256 26ae7c85553bcc40766d384fa94b85d40357914dfb3b0c420f2111dbfd2a8734,
  macOS arm64, LLVM backend).
