# A static file is checked by path and opened again by path

**Status:** open. Found in review 2026-12-23.

`static_file_real_path` (`src/lib/nogc_async_mut/http_server/static_file.spl`)
resolves links and checks that the file is inside the root. The size and the
bytes are then read by path again, and a large response opens the path once
more for each window. Who can replace a file by a link between the check and
the open gets a file from outside the root served.

**Needs:** write access inside the static root. Without it there is no attack.

**Fix:** open once with every link refused (`openat2` with `RESOLVE_BENEATH`, or
a walk with `O_NOFOLLOW`), and take type, size and bytes from that descriptor.
The runtime has no such open for Simple code yet.
