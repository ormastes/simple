# selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16

**Status:** FIXED (P2)

Observed on Windows 2026-12-16 with the natively built non-Stage-4 slim-core debug CLI built from release/1.0.0 source (phased-selfhost/p4-from-p3b/bin/simple-debug-nostage4.exe, sha256 1e25cb713a5ef0879fff1047c48e283c8dd83094eec3d6ee1f2ff76fc31e5b7f, version Simple v1.0.0-rc.1, passed the bootstrap Hello gate). test --mode native test/01_unit/lib/nogc_sync_mut/dns/dns_qtype_encoding_spec.spl reported degraded=smf-compile-error:35:12:expected_newline_or_';'_after_sta... (message source parser_stmts.spl:495; degrade tag produced at src/app/test_runner/nogc_sync_mut/test_runner_execute.spl:1160). the runner reported MC/DC: DEGRADED and the run degraded to the interpreter, which then hit selfhosted_interpreter_array_builtin_methods_unresolved_2026-12-16, plus E-EXECUTION-NATIVE-REQUIRED: whole-program native execution is unavailable on this route. Line 35 of the spec is the comment line '# @manual: primary' (the line right after the closing triple-quote of the header docstring at line 34); col 12 is the first character of `primary`. Whether the reported position refers to this file or to another source is not confirmed.

## Resolution 2026-12-19 (Wave C1-B)

1. Replaced the manual index `while` loop in `spipe_helpers_used` (`src/app/test_runner/nogc_sync_mut/spipe_expect_strip_policy.spl`) with `for helper_name in helper_names:`, eliminating the Stage-2 interpreter out-of-bounds crash (`spipe_expect_strip_policy.spl:160:22`) in `standalone_smf_expect_syntax_repro_spec.spl` Example 3.
2. Removed the 6 body-less forward declarations (`E-SFFI-016`) from `src/lib/nogc_sync_mut/dns/wire.spl` and imported `dns_get_header_id`, `dns_get_header_flags`, `dns_get_header_qd_count`, and `dns_get_header_an_count` from `std.nogc_sync_mut.dns.query`.
3. Verified `standalone_smf_expect_syntax_repro_spec.spl` (`3/3 PASS`), `standalone_smf_expect_syntax_prevention_spec.spl` (`1/1 PASS`), and `test_runner_spipe_expect_helper_spec.spl` (`2/2 PASS`) on BOTH Rust seed (`sha256:c5c106ccbc97...`) and admitted Stage-2 LLVM (`sha256:d49786bf6ddd...`), plus `dns_qtype_encoding_spec.spl` (`3/3 PASS`) and `compile src/lib/nogc_sync_mut/dns/wire.spl --format=smf` (`rc=0`, 128 KB SMF, zero `E-SFFI-016`).

Shard: `db/selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16.sdn`. Status: closed (`disposition=fixed`).
