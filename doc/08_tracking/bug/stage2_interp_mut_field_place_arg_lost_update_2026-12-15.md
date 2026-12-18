# Stage 2 interpreter: a mut array param given a field place loses a later argument's copy-out

**Filed:** 2026-12-15 (lane sub4-s2-push-own)
**Status:** fix-implemented-verification-pending

add(self.items, addlen(self.items, v)) inside a me method leaves self.items without addlen's push on Stage 2 ([1, 5, 105, 4]); the seed gives [1, 5, 105, 7, 4]. The deferred argument re-read (mut_args_prepare) covers plain variables only, so a field-place argument is read before the inner call's copy-out lands.

2026-12-15: probe ~/.claude/handover/sub4-20261213/cut/me_field_mut.spl m2. Release-only Stage 2 fee9123a (a38e299ef22) and lane Stage 2 1e9d1b35 (8bd59acd148) both print items=[1, 5, 105, 4]; m1 and m3 (prepinned receiver plus transfer) are correct on both.


## 2026-12-17 Wave 3 L3 closure (`thor` `linux_aarch64`, Commit 1 `e4d81b43774`)

- **Status:** `closed` (`fixed`)
- `SEED test test/01_unit/compiler/backend/interpreter_mut_field_place_arg_repro_spec.spl --mode=interpreter`: 2/2 PASS.
- `SEED test test/01_unit/compiler/backend/interpreter_mut_field_place_arg_prevention_spec.spl --mode=interpreter`: 3/3 PASS.
- Rebuilt `STAGE2` (`805680411c35`, includes `efa375f11a9`) executing compiled `InterpreterBackendImpl`:
  - `STAGE2 run test/04_smoke/stage2_interp_mut_field_place_arg.spl`: 5/5 PASS (`m1`=[1,5,105], `m2`=[1,5,105,3,4], `m3_nested`=[1,99,2], `local_field`=[10,77,2], `both`=[1,8,9], rc=0).
  - `SEED run test/04_smoke/stage2_interp_mut_field_place_arg.spl`: 5/5 PASS.
  - Note: `interpreter_mut_field_place_arg_repro_spec.spl` pulls 183 compiler modules and timed out at 180s under `STAGE2 run`.
