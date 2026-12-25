# Native: get on a local Dict<text, f64?> built from bare floats reads the float as bits

**Status:** verification_pending

A local `Dict<text, f64?>` whose literal holds only bare floats reads garbage through `.get`. Also on release 5760ea8aca2 without group I.

Measurements and log: `db/native_dict_of_bare_floats_get_reads_bits_2026-12-25.sdn`.
