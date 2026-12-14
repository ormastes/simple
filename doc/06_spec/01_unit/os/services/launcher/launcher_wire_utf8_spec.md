# Launcher wire UTF-8

Run `bin/simple test test/01_unit/os/services/launcher/launcher_wire_utf8_spec.spl --mode=interpreter`.

Corrupt one byte of a valid app ID or argument without changing its encoded length.
Both decodes must return a failed view. A valid empty argument and the following
Korean argument must round-trip unchanged.
