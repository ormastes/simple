# System Test Plan: Simple Native Build Modes

**Date:** 2026-12-03
**Feature:** `simple_native_build_modes`
**System Spec:** `test/03_system/app/compiler/feature/simple_native_build_modes_spec.spl`
**Generated Manual:** `doc/06_spec/03_system/app/compiler/feature/simple_native_build_modes_spec.md`

## Scenarios & Traceability

| Scenario | Covered REQs / NFRs | Verification Method |
|---|---|---|
| Preset resolution (`dev`, `debug`, `release`) & legacy aliases (`prod`, `--release`, `-g`) | REQ-001, REQ-002 | Resolver + CLI parser unit/SPipe checks |
| Deterministic precedence (`preset -> simple.sdn profiles: -> target -> SIMPLE_LINKER -> cli`) & `--explain-profile` SDN | REQ-003, REQ-004, REQ-005 | Fixture `simple.sdn` + resolver + `--explain-profile` output checks |
| Positional vs coordinator parity (unknown `--lto=bogus` and contradictory `--profile=release --spy=balanced` fail identically) | REQ-002, REQ-003, REQ-006 | Both `cli_native_build_option_error` and positional path assertions |
| LTO capability gating (`thin`/`full` allowed on LLVM+`lld`, rejected on Cranelift or incompatible linker) | REQ-006, REQ-009 | Option normalization + backend/linker capability checks |
| Spy policy modes (`off` deterministic equivalence, `balanced`, `full_functions`, `--profile=debug --opt-level=aggressive`) | REQ-007, NFR-002 | `driver_xray_policy` & profile resolution checks |
| Debug info/storage & cache isolation (`dev`, `debug`, `release`, `phase3-dev`, `phase4-prod`) | REQ-008, REQ-010, REQ-011, NFR-004 | Cache namespace & receipt identity checks |
| `dev` compile-speed fast paths (sealed runtime archive/entry cache, no `nm`/`which` hot-path spawn, bounded `warm_names`) & Go comparison | REQ-012, NFR-001, NFR-003 | Differentiating unit checks + rebuilt Stage 4 paired cross-language benchmark |
