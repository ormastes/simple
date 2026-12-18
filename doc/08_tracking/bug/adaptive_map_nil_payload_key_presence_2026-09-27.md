# Generic adaptive map key presence with nil optional payload (2026-09-27)

Status: VERIFIED on interpreter (2026-12-11, `kimi-win-rel100-sub1-lane4`); native lane not run on this Windows host.

`AdaptiveMap.contains_key` used `self.get(key) != nil`, and `AdaptiveMap.remove` and `OrderedMap.remove` used a nullable value lookup as the existence guard. A key whose value is an optional nil must remain present until removed. Key membership is independent of the stored value.

`AdaptiveMap` now checks keys in its active linear, hash, or ordered storage, while preserving lookup/hit/miss counters for `contains_key`. `AdaptiveMap.remove` and `OrderedMap.remove` use key membership to authorize removal. Focused specs insert an optional nil value, switch the adaptive map through all three algorithms, then remove it; a direct ordered-map case checks the same invariant.

The isolated `build/item7-stage2-stable-site.exe` compiled the focused 28-module native closure with no collection or probe-file failure, but the build failed on unrelated `src/lib/nogc_sync_mut/src/math/rendering.spl`: unresolved `to_latex` on its untyped receiver. See `D:\wk-profile-switchable-item7-20260926\build\item7-optional-map-narrow-build-20260927.log`. No executable was linked, and these new specs have not run on an admitted pure-Simple runner. The behavior remains unverified.

## Verification receipt (2026-12-11, `kimi-win-rel100-sub1-lane4`)

- Runner: `C:/dev/simple/src/compiler_rust/target/win-gnu/bootstrap/simple.exe` (Rust bootstrap seed built from `release/1.0.0`), `--mode=interpreter --clean`.
- Command:
  `SIMPLE_BINARY=C:/dev/simple/src/compiler_rust/target/win-gnu/bootstrap/simple.exe C:/dev/simple/src/compiler_rust/target/win-gnu/bootstrap/simple.exe test test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_collections_spec.spl test/01_unit/lib/nogc_sync_mut/src/collections/ordered_map_spec.spl --mode=interpreter --clean`
- Results:
  - `adaptive_generic_collections_spec.spl`: **10 total, 10 passed, 0 failed**.
  - `ordered_map_spec.spl`: **10 total, 10 passed, 0 failed**.
  - Sibling regression check (`coverage/adaptive_map_mcdc_spec.spl`, `coverage/ordered_map_mcdc_spec.spl`): **24/24** and **7/7** passed.
- Coverage added:
  - `AdaptiveMap<i64, text?>`: insert a nil optional payload, switch through Linear -> Hash -> Ordered before removing in each target representation; assert `contains_key` stays true, lookups count as hits, `get`/`remove` return `Some(nil)` while present, and removal leaves `len() == 0` with a subsequent `remove` as a no-op.
  - Auto-promotion (`AdaptiveMap.with_profile`, `lookup_promotion_count: 2`): promote to Hash while holding a nil-payload key, then verify `contains_key`/`get`/`remove` keep key membership independent of the nil payload.
  - `OrderedMap<i64, text?>`: nil payloads on a root with two children plus two leaves; verify `Some(nil)` vs `None` (`nil`) on lookup, two-child root removal, leaf removals, and reinsertion into the emptied map.
- Interpreter vs native note: on the interpreter, `Option<Option<text>>` keeps `Some(nil)` distinct from `None` (`nil`), whereas native nullable pointers flatten them. Assertions on present nil payloads therefore use `to_equal(Some(nil))` (true in both lanes), and absent keys use `to_be_nil()`.
- Native lane: not executed in this lane (no admitted pure-Simple native binary on this Windows host; Rust seed used per lane instructions).

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/lib/nogc_sync_mut/src/collections/ordered_map_spec.spl`: `FAIL` (`rc=1`, `75.54s`, `entry-closure module surface error: module surface name disagrees with its path derivation`).
- `test/01_unit/lib/nogc_sync_mut/src/collections/adaptive_generic_collections_spec.spl`: `FAIL` (`rc=1`, `78.68s`, `entry-closure module surface error: module surface name disagrees with its path derivation`).
- **Reason kept `verification_pending`:** Both specs fail phase-2 module surface check under Stage-4 Windows `simple.exe run`, and native-lane verification on a qualified producer remains pending.
