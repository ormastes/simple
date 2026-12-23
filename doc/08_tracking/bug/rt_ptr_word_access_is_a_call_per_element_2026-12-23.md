# rt_ptr_read_i64 and rt_ptr_write_i64 are a call per element

**Bug ID:** `rt_ptr_word_access_is_a_call_per_element_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/runtime/runtime_native.c`
**Reproducible by:** measurement only, see below
**Shard:** `doc/08_tracking/bug/db/rt_ptr_word_access_is_a_call_per_element_2026-12-23.sdn`

## Description

The blur loops of the web renderer use `rt_ptr_read_i64` and `rt_ptr_write_i64`. Every access is a call whose
work is two tests (address <= 0 and offset < 0 abort) and one load or store.

## Proposal

Let the native build inline a definition with the SAME two tests. Dropping the tests is rejected. The
kernel's variant of these functions is judged separately.

## Evidence

Not measured. The estimate for a 1024 x 720 surface is 35 to 50 of 144 ms.
