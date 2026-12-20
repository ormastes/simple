# Installed IDE terminal editing

**Execution pending.** This operator manual describes the Linux terminal
portion of PH-09. A successful run requires a native IDE binary. A capability
report or a kernel test alone cannot establish this result.

## Run the check

Use the Linux x86-64 IDE package built from this checkout by the release tool
builder. Set `SIMPLE_RELEASE_COMPILER` to the published host compiler and
`SIMPLE_RELEASE_TAG` to its actual release tag. The build records the compiler,
target and tool artifact in its receipt.

```sh
sh scripts/release/cross-compile-platform-tools.shs \
  --platform linux-x86_64 --tools ide --compiler "$SIMPLE_RELEASE_COMPILER" \
  --simple-rc-tag "$SIMPLE_RELEASE_TAG" --out "$PWD/build/ide-qual" \
  --cache-dir "$PWD/build/ide-qual-cache" --threads 2
export IDE_BINARY="$PWD/build/ide-qual/bin/ide"
python3 scripts/check/check-ide-installed-tui.py "$IDE_BINARY"
```

Use Python 3.11 or newer. The binary may also come from an installed package
with source and compiler provenance. Keep the build receipt with the checker
output so the recorded IDE digest can be matched to the qualified package.

To capture the same scenario through SPipe, run
[`ide_installed_tui_spec.spl`](../../../../../../test/03_system/app/ide/feature/ide_installed_tui_spec.spl)
with `IDE_BINARY` configured in the test environment. Choose one runner per
verification session. The spec invokes the Python checker once.

## Observe the extension

1. Open a fresh Markdown note containing `sample note` and a unique suffix.
   Use `"$IDE_BINARY" --tui --profile studio note.md`. The Studio profile
   leaves Markdown inactive. The default editor profile activates Markdown
   when the initial file selects that language.
2. Enter `:ext markdown-language`. Expect `markdown-language inactive`.
   The command reads the extension state without loading it.
3. With the cursor on the first word, enter `:bold`. Expect
   the edited line and `markdown: toggle bold` in the same session.
   Repeat the status command and expect
   `markdown-language active`.
4. Save with `:w` and quit with `:q!`. The checker compares the entire
   file with `**sample** note` followed by the original suffix and newline.
5. Reopen the note in a fresh default editor process. Verify the edited
   line and confirm opening the Markdown document activated its extension.

The checker uses a temporary working directory and a pseudo-terminal. It
reports the executable path and SHA-256 digest only after both processes
exit successfully. A missing prompt, timeout, incorrect saved file or
nonzero exit fails the scenario. Reopening in a fresh process does not
exercise live extension unload, worker restart, diagnostic revision or
cancellation, or GUI presentation.
