# Rust seed: a module variable used without an import is read as a tagged value

- Status: OPEN
- Found: 2026-12-23
- Component: Rust seed, native code (cranelift). The released compiler rc.71 is
  not affected: the same cases are right there.

## What happens

A module may name a variable or constant of another module without importing it,
and the seed accepts it. If the type is i64, i32 or f64, the compiled code then
treats the stored plain number as a tagged value. It reads an eighth of the
number, and a write does not reach the owner. There is no error or warning.

## Measured

A generated program with 50 cases for each way of naming the variable, built
with the seed (sha256 9c4e0d1d35fd32566d6b1154ba2d4e5d24775f84b18d7ae59a73d6171ab96518)
and run as a Linux process:

| Way of naming | Wrong |
|---|---|
| imported, public (three import forms) | 0 of 50 each |
| imported, name starting with `_` | 0 of 50 |
| not imported, public or private | 33 of 50 each |

Without an import, `now >= deadline` gives the wrong answer. bool, text and
arrays are right.

The write also damages the owner's value for every other module. An early run
showed 12 wrong cases for imported private names; they came from this, and are
gone when that form runs first.

## Places in the x86_64 desktop kernel

Every load of a module variable by another module was checked in the machine
code of the kernel. Two names are used without an import and read as tagged:

- `src/os/kernel/ipc/syscall_ipc.spl`: `IPC_OWNED_SOURCE_OWNER_MISMATCH`
- `src/os/services/wm/wm_service_protocol.spl`: `WM_MIN_WINDOW_DIMENSION`

The same check also reports `CUDA_SUCCESS` in
`src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl`, in the test hook
`launch_kernel`. That name is imported but has no type, so it is not this
fault. Its value is 0, which is the same number tagged or not.

By reading the source, none is on the desktop's paint or input path. They are
left as they are. Importing the name avoids the fault.

## Correction to an earlier commit

182df969da0c0 says that a module variable "imported from another module and read
directly has no static type in a native build". Both parts are wrong.
`_web_render_deadline_us` was not imported in that file, and that is the cause.
And it was seen with the Rust seed only; rc.71 was measured right.

## Wanted

The seed should resolve the name to the owner's typed variable, or reject it.
