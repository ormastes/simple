# Native file-lock facade export has no resolved origin

Status: open. A7 direct native history diagnostic at source `3fb562664da` uses the admitted attempt-six Stage2 compiler. The `std.nogc_sync_mut.io.{file_lock_acquire}` import produces the actual HIR error `unresolved name: file_lock_acquire` / undeclared import from `lib.nogc_sync_mut.io.file_lock_acquire`, both history lock call sites. The compiler also reports an unresolved re-export chase from that facade.

The facade's `src/lib/nogc_sync_mut/io/__init__.spl` has an `export SffiFileLock, file_lock_acquire` declaration but no explicit origin for the sibling SFFI module. The existing [resource wrapper spec](../../../test/01_unit/io/file_lock_resource_wrapper_spec.spl) imports the checked wrapper directly from `std.nogc_sync_mut.sffi.io`. The A7 history diagnostic uses that existing resource-owning wrapper rather than introducing raw runtime calls or changing lock semantics. Direct wrapper native qualification is a separate test; this source observation alone does not prove it works.

Fix the owning facade origin and run the public import/typed wrapper conformance matrix when the compiler is available. Do not infer the facade's ABI or interpreter support from the direct wrapper. See also the [existing wrapper verification remainder](image_wrapper_close_needs_live_handle_fixture_2026-08-07.md).
