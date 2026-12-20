# UTF-8 bootstrap CLI values

Run `bin/simple test test/02_integration/runtime/bootstrap_cli_utf8_spec.spl --mode=interpreter`.

This spec calls the bootstrap plan interface without launching a child.
The fixture and authority script paths must retain the full suffix after
multibyte characters. Two session executables differing in the last byte
must stay distinct. A timeout containing a full-width digit must fail with
the complete original value in its diagnostic.
