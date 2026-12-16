# selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16

**Status:** OPEN (P2)

Observed on Windows 2026-12-16 with the natively built non-Stage-4 slim-core debug CLI built from release/1.0.0 source (phased-selfhost/p4-from-p3b/bin/simple-debug-nostage4.exe, sha256 1e25cb713a5ef0879fff1047c48e283c8dd83094eec3d6ee1f2ff76fc31e5b7f, version Simple v1.0.0-rc.1, passed the bootstrap Hello gate). test --mode native test/01_unit/lib/nogc_sync_mut/dns/dns_qtype_encoding_spec.spl reported degraded=smf-compile-error:35:12:expected_newline_or_';'_after_sta... (message source parser_stmts.spl:495; degrade tag produced at src/app/test_runner/nogc_sync_mut/test_runner_execute.spl:1160). the runner reported MC/DC: DEGRADED and the run degraded to the interpreter, which then hit selfhosted_interpreter_array_builtin_methods_unresolved_2026-12-16, plus E-EXECUTION-NATIVE-REQUIRED: whole-program native execution is unavailable on this route. Line 35 of the spec is the comment line '# @manual: primary' (the line right after the closing triple-quote of the header docstring at line 34); col 12 is the first character of `primary`. Whether the reported position refers to this file or to another source is not confirmed.

Shard: `db/selfhosted_standalone_smf_compile_rejects_spec_syntax_2026-12-16.sdn`. Status: open.
