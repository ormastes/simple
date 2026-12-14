# Stage2 attempt 5: IR SHM strict decimal conversion used the wrong type

Frozen candidate `e3035511ecb10c23d90591c3992142bce155e29c` exited 1
during Stage2 native compilation (before the SDN full-CLI candidate could
be exercised). Exact failure in `driver_compiler_type.spl:86:9`,
`_driver_ir_shm_parse_strict_nonneg_i64_v1`:
`SPL-PAT-001 pattern Some(_) expects Option<T>, found i64`.
Log: attempt-5 `logs/x86_64-unknown-linux-gnu/stage2-native-build.log`.

The existing owner decision recorded in
`driver_build/unit_action_key_v1.spl` distinguishes plain
`text.to_i64()` from checked `text.to_int()`. Change the strict IR SHM
policy parser to the latter, with explicit decimal normalization and an
i64 maximum bound before conversion. Preserve rejection of non-digits,
negative/positive signs and nonpositive capacity. This is a type-contract
repair, not a weakening of pattern validation.

The existing parity specification now asserts the maximum representable
positive value, long leading-zero input, overflow, invalid characters,
signs and zero. It must run with the actual installed compiler. Attempt 5
does not qualify the pending SDN facade repair or any SDK functionality.
Attempt 6 is the remaining bounded full bootstrap repair cycle.

The focused pre-attempt-6 scan of compiler/CLI/common source found one
additional exact match text.to_i64() pattern in
object_handoff_link_bridge_v1.spl. Its strict signed integer reader now
uses the checked conversion with signed i64 bounds and normalized digits.
The existing linker transport round-trip spec asserts max, leading zeros,
overflow on both signed boundaries, a sign without digits and nondigits.
This is preventive source review, not an observed second compiler failure.
