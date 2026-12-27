# The wlink cases skip on any output that contains "not found"

**Status:** FIXED (P3, 2026-12-27). Found in review69 (F2), 2026-12-23.

`wlink_error` in `test/03_system/feature/app/remote_baremetal/remote_baremetal_runtime_spec.spl` previously turned any output containing `"not found"` into `skip: wlink device not connected`. It now matches probe-missing diagnostics (`WCH-Link not found`, `Probe not found`, `probe not found`, `No such device`) and checks USB permission denial (`Access denied`, `LIBUSB_ERROR_ACCESS`, `Permission denied`) first, so unrelated `"not found"` errors (missing chip name, file, or command) fail instead of silently skipping.

## The text of the tool

A web search result for `src/error.rs` of wlink 0.1.1 (docs.rs) shows for a missing probe:

```
#[error("WCH-Link not found, please check your connection")] ProbeNotFound
```

Only the search result was read, not the file itself. Nobody here has seen the output of a real run: wlink is not on this host, and
older versions may print something else.

## To do

On a host with wlink and no probe, note the version and the output of the three commands. Then compare with that whole text instead of
"not found", and drop "No such device" if wlink never prints it. The same run with a probe but without the USB rights shows
whether "Access denied" is the right text for the failure.
