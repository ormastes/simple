# Verified CAS Short-Borrow Non-Escape Specification (`TODO 1142`)

**Source Spec:** [verified_cas_short_borrow_non_escape_spec.spl](../../../../../../test/01_unit/compiler/borrow/verified_cas_short_borrow_non_escape_spec.spl)
**Covers:** `src/compiler/80.driver/cache/cas/verified_cas_store.spl`, `src/compiler/55.borrow/borrow_check/mod.spl`

## Overview

`verified_cas_store.spl` previously passed `&fview: &ReadOnlyFileViewV1` to `_cas_buffered_read_slice_v1`, which caused `nogc_strict` borrow checking to propagate the `&fview` short borrow into the `Result<[u8], text>` return and fail Stage-5 `simple_build_runner` with `"returned out of the short-borrow boundary"`. Passing `fview: ReadOnlyFileViewV1` by handle value directly to `file_view_buffered_read_v1` eliminates the synthetic `&fview` borrow while leaving strict `BorrowChecker` escape enforcement intact.

## Scenarios

1. **Handle-Value Signature:** Confirms `_cas_buffered_read_slice_v1` takes `fview: ReadOnlyFileViewV1`, reads via `file_view_buffered_read_v1`, and has no `&fview` call sites remaining.
2. **Strict Non-Escape Admission:** Runs `BorrowChecker.check_function` in `nogc_strict: true` mode returning a class-1 slice result without errors.
3. **Negative Escape Control:** Verifies that returning a result derived from a real `&local` short borrow still triggers `"returned out of the short-borrow boundary"`.
