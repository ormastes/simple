# Execute imported runtime aliases in a native program

The integration scenario for todo 1138 exercises REQ-COMPILER-001 with the configured self-hosted compiler. It needs a working native linker and the Simple runtime. [Executable SPipe specification](../../../../../test/02_integration/compiler/backend/bodyless_extern_alias_native_spec.spl)

1. Create two modules in a process-specific fixture directory. The provider gives Simple names to the runtime operations for creating and reading an atomic integer. The consumer imports both names.
2. Invoke native-build on the consumer with the fixture as the source root. Require a successful build and a fresh executable.
3. Run the executable. The consumer stores 7 through one alias and reads it through the other. The process must exit successfully and print exactly `7`.
