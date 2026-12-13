# Seed runtime: file reads from an auto-invoked `main` fail with "file text input allocation failed"

Status: CLOSED on 2026-12-13 after a self-hosted replay on Linux aarch64.

## Verification

At release checkout `969ce7c9190e`, Stage 2 `20c3a4a7795e` ran the automatic
and top-level fixtures under `test/fixtures/interpreter_file_main/`. Both
printed `ok 8843` once and exited 0. This matches the byte count of
`src/compiler/30.types/type_infer/generic_calls.spl`. The original example
below also explicitly calls `main()`, so it printed the same result twice.

After removing the top-level workaround, the coverage wrapper instrumented
that source with 27 decisions and 35 conditions, wrote a nonempty shadow
containing the function and probe calls, and returned 0. An unknown command
printed usage and returned 2. In this checkout the script interpreter
discarded the integer return from main and rejected `rt_exit` as unbound.
The wrapper therefore reads the result from a private temporary file.

These are direct compiler and CLI results. The integration specs capture
the checks for future runs. The original seed allocation cause remains
unknown.

## Historical report

**Severity:** Blocking for any script that defines `fn main()` and reads a file on the Rust bootstrap seed (`src/compiler_rust`, `cargo build --profile bootstrap`, Windows llvm-mingw lane, 2026-11-01 build).
**Affected runtime path:** `src/lib/nogc_sync_mut/io/file_text_session.spl` (`text_byte_buffer` / `text_bytes_concat_checked` under `FileTextSession.read`), reached through `std.io_runtime.file_read_result` / `file_read` / `read_file`.
**Found by:** MC/DC module coverage tool lane (`doc/05_design/generics_coverage_mcdc.md`).
**Path:** `bug` track.

## Symptom

Same file, same cwd, same import (`use std.io_runtime.{file_read_result, file_exists}`), interpreter mode (`SIMPLE_NO_JIT=1` makes no difference):

```
# top-level script statements (build/probe_a.spl)
A exists=yes
A result ok len=8907

# identical calls inside `fn main():` (build/probe_b.spl, main auto-invoked)
B exists=yes
B result err=file text input allocation failed
B local err=file text input allocation failed
```

`file_exists` succeeds in both contexts; only the text-session byte-buffer
allocation fails under the auto-invoked `main`. The failure is silent for
callers that use `file_read` / `read_file` (they return `""`), which made the
CLI appear to "instrument zero decisions" and write 0-byte shadow files.

## Repro

```
BIN=build/cargo-target/bootstrap/simple.exe
cat > /tmp/p.spl <<'EOF'
use std.io_runtime.{file_read_result}
fn main():
    match file_read_result("src/compiler/30.types/type_infer/generic_calls.spl"):
        case Ok(c): print "ok " + c.len().to_text()
        case Err(e): print "err " + e
main()
EOF
"$BIN" run /tmp/p.spl          # err file text input allocation failed
```
Remove the `fn main():` wrapper (keep the body at top level) → `ok 8907`.
