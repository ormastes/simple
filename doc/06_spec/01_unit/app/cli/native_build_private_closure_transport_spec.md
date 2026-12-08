# Invocation-private no-cache closure transport

Executable: `test/01_unit/app/cli/native_build_private_closure_transport_spec.spl`.

The owner creates two secure temporary directories without changing frontend-cache
configuration. A deliberately unconfirmed child join retains the first owner's
probe bytes; a confirmed join retires that directory without altering the other
owner. This is a filesystem-lifetime test, not a fabricated native request receipt.

Join confirmation is decided by the worker's exit status alone: exits 0 and 1
are confirmed (a `[TIMEOUT:` string in stderr does not flip them), while the
wrapper's -1 (also as zero-extended 4294967295), -2 and 124 leave the join
unconfirmed so the private transport is retained.
