# The module resolver does not build natively: `clone` has no definition

Seen 2026-12-31 on linux_aarch64 with a stage 2 compiler and the signatures of PR 22786.
The program (it must lie under `test/`, because the factory functions are private):

```simple
use compiler.loader.module_resolver.types.{ModuleResolver, ModulePath, moduleresolver_new, resolvedmodule_directory}
use compiler.loader.module_resolver.manifest
use compiler.loader.module_resolver.resolution
use std.nogc_sync_mut.io.dir_ops.{dir_create_all, dir_remove_all}
use std.nogc_sync_mut.io.file_ops.{file_write}

fn main():
    val root = "build/nb22425/resroot"
    dir_remove_all(root)
    dir_create_all(root + "/src/dom")
    file_write(root + "/src/dom/__init__.spl", "mod dom\npub mod open_child\nmod hidden_child\nexport use inner.\{A, B\}\n")
    file_write(root + "/src/leaf.spl", "export X, Y\nfn x():\n    pass\n")
    var r = moduleresolver_new(root, root + "/src")
    match r.load_manifest(root + "/src/dom"):
        case Ok(m): print("load ok {m.name}")
        case Err(e): print("load err {e}")
    match r.check_child_module_access(root + "/src/dom", "open_child"):
        case Ok(a): print("open {a}")
        case Err(e): print("open err")
    match r.check_child_module_access(root + "/src/dom", "hidden_child"):
        case Ok(a): print("hidden ok {a}")
        case Err(e): print("hidden refused")
    match r.resolve(ModulePath(segments: ["crate", "leaf"]), root + "/src/a.spl"):
        case Ok(m):
            print("resolve ok {m.path}")
            match r.get_exports(m):
                case Ok(x): print("exports {x.len()} {x[0]}")
                case Err(e): print("exports err")
        case Err(e): print("resolve err")
    match r.resolve(ModulePath(segments: ["crate", "nosuch"]), root + "/src/a.spl"):
        case Ok(m): print("missing ok")
        case Err(e): print("missing refused")
    dir_remove_all(root)
```

| lane | result |
|---|---|
| seed, interpreter | runs |
| seed, default run | `Function 'DirectoryManifest.clone' not found` |
| `native-build` | `MIR lowering error: unresolved method call: clone` in manifest.spl:82,97 and resolution.spl:527-555 |

Status: open.
