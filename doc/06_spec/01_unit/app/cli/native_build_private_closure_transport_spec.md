# Invocation-private no-cache closure transport

Executable: `test/01_unit/app/cli/native_build_private_closure_transport_spec.spl`.

The owner creates two secure temporary directories without changing frontend-cache
configuration. A deliberately unconfirmed child join retains the first owner's
probe bytes; a confirmed join retires that directory without altering the other
owner. This is a filesystem-lifetime test, not a fabricated native request receipt.
