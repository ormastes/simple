# Stage 2 interpreter: a mut array param given a field place loses a later argument's copy-out

**Filed:** 2026-12-15 (lane sub4-s2-push-own)
**Status:** fix-implemented-verification-pending

add(self.items, addlen(self.items, v)) inside a me method leaves self.items without addlen's push on Stage 2 ([1, 5, 105, 4]); the seed gives [1, 5, 105, 7, 4]. The deferred argument re-read (mut_args_prepare) covers plain variables only, so a field-place argument is read before the inner call's copy-out lands.

2026-12-15: probe ~/.claude/handover/sub4-20261213/cut/me_field_mut.spl m2. Release-only Stage 2 fee9123a (a38e299ef22) and lane Stage 2 1e9d1b35 (8bd59acd148) both print items=[1, 5, 105, 4]; m1 and m3 (prepinned receiver plus transfer) are correct on both.
