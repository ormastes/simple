# Seed native runtime selection does not bind the requested archive

A Linux AArch64 seed at `b73f80c0d57` linked and ran an executable that
required `rt_seed_closure_abi_v1` despite a supplied runtime root whose
archive did not define it. An open trace showed only the generated
`build/simple-core/libsimple_runtime.a` being opened. The source root
contained the adapter added by #16711.

For an explicitly identified C capsule, code generation and final linking
need a shared verified archive identity. A runtime search directory and an
observable symbol in the resulting ELF leave archive identity unresolved.

## Reproduction

Use the `b73f80c0d57` Linux AArch64 seed, an older runtime root containing a
`core-c-bootstrap/libsimple_runtime.a` without the adapter, and sources
containing #16711. Save this as `src/entry.spl` in a temporary project.

```simple
extern fn rt_seed_closure_abi_v1() -> i64

fn main() -> i64:
    val capsule = rt_seed_closure_abi_v1()
    if capsule == 0:
        return 1
    print("closure descriptor present")
    0
```

```sh
nm -g --defined-only "$runtime_root/core-c-bootstrap/libsimple_runtime.a" |
    rg ' rt_seed_closure_abi_v1$'
SIMPLE_RUNTIME_PATH="$runtime_root" SIMPLE_LIB="$source_root/src" \
    strace -f -qq -e trace=openat -o archive-opens.trace \
    "$seed" compile --native --backend=cranelift --no-strip -o old-capsule src/entry.spl
./old-capsule
rg 'libsimple_runtime\.a".* = [0-9]+' archive-opens.trace
```

The first search found no definition. The compiled program printed
`closure descriptor present`. The sole successful runtime-archive open named
the generated `build/simple-core/libsimple_runtime.a`.

| Artifact | SHA-256 |
|---|---|
| Executed seed | `ab93b12bba716a73f01423dc566021976d049b7e93a32c0fdbbb270fe43255ab` |
| Archive under supplied root | `0893fe97d53e49c64eb2f9960147bee4fc328727955065f388686eadf0b529d0` |
| Generated archive | `356025e35c724954312423a751dd498acf1b5f61ae4a67c6afe967ee1b683ff8` |
| Executed ELF | `4dd5a090e9cc00e44241beaa52775569fb3bbbb8c674a23c4d9ddd065677d509` |
