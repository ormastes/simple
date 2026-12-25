# A lambda parameter loses against a function that the program imports

Status: open, P1. Found 2026-12-24 with the FTP client and the file explorer. Seed only: the native build of rc.78 is right.

A library keeps `\path, is_dir: fs.begin_remove(path, is_dir)` in a record field. As soon as the program that uses it imports the
library function `is_dir` and calls the field directly, `steps.begin_remove(path, false)`, the name in the lambda body is that
function, not the parameter. No warning; the function counts as true.

It depends on the way of the call. Cause found by lane L16, by reading: the seed marks the parameters of a lambda as local only on some
call paths. A lambda called from a record field, from a dictionary, or through map, take_while and the like loses; `val remove = made.remove` and
then `remove(...)` does not. The FTP client and the explorer use the first form.

## Measured (seed, `bin/local/simple run`)
The same program twice: a remove step of `os.apps.file_explorer.places.local_steps`, called with `false` for an ordinary file.

| imports of the entry file | flag that arrives | result |
|---|---|---|
| without `is_dir` | false | the file is removed |
| with `is_dir` from `std.nogc_sync_mut.io_runtime` | true | "cannot remove directory", the file stays |

The library file was the same both times and does not import `is_dir`.

The small case below, 2026-12-24:

| call | seed | native, rc.78 |
|---|---|---|
| from the field, `made.remove("x", false)` | `x as a folder`, wrong | `x as a file` |
| through a local, `val remove = made.remove` | `x as a file` | `x as a file` |
| from the field, parameter named `folder` | `x as a file` | `x as a file` |

## Small case (two files)
```simple
# lam.spl
struct Remover:
    remove: fn(text, bool) -> text
fn show(path: text, folder: bool) -> text:
    if folder: "{path} as a folder" else: "{path} as a file"
pub fn remover() -> Remover:
    Remover(remove: \path, is_dir: show(path, is_dir))

# main.spl
use std.nogc_sync_mut.io_runtime.{is_dir}
use .lam.{remover}
fn main() -> i64:
    val made = remover()
    print "{made.remove("x", false)} {is_dir("/tmp")}"
    0
```
Expected: `x as a file true`.

## Why P1
Any lambda parameter of any library can be hit by a name that its user imports, and the library cannot see it.

## Repair
The parameters of a lambda come before every function name, on every call path of the seed, as native builds already do. Worked around by another parameter name in
`ftp/remote_fs_ftp.spl` and `remote_fs/remote_steps.spl`; `test/03_system/ftp_client/unit/remove_file_spec.spl` imports `is_dir` on purpose.
