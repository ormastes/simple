# MinGW executable timestamp policy

The compiler supplies `-Wl,--no-insert-timestamp` before caller link flags. The source-contract spec checks the placement within the MinGW executable linker.

For the native check, compile one Hello object with the pinned llvm-mingw clang. Link that object twice at least two seconds apart to the same output path with the default flag. Save each executable and compare all bytes, inspect the COFF timestamp for zero, and execute each copy to verify Hello output and exit status. Supply `-Wl,--insert-timestamp` after the default for a control and check for a nonzero COFF timestamp.
