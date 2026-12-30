# Updates of installed apps

`spm app updates` reports and installs newer versions of apps installed in the
SPM store. It is separate from `spm update` / `spm outdated` (project
dependencies) and `simple update` (toolchain).

```bash
spm app updates status [PKG]            # last known result, no network
spm app updates check [PKG]             # ask the installation owner now
spm app updates open PKG                # revalidate, show the owner's step
spm app updates open PKG --apply        # install it as a new store generation
spm app updates configure               # show settings
spm app updates configure --notification=repeat --reminder-days=14
spm app updates configure PKG --skip    # not this version; a higher one shows
spm app updates configure PKG --later   # remind once after later_days
spm app updates configure PKG --clear   # forget skip and later
```

All commands accept `--store-dir=DIR`; `status` and `check` accept `--json`.
After `--apply`, `spm store rollback PKG` returns to the previous generation.

## Settings

In `<spm config dir>/config.sdn` (`SIMPLE_SPM_CONFIG_DIR` overrides the place):

```sdn
updates:
  enabled: true
  check_interval_hours: 24
  notification: once        # off | once | repeat
  reminder_days: 30
  later_days: 30
  presentation: banner      # banner | dialog (needs a GUI host; none yet)
  allow_metered: false
```

`SIMPLE_NO_UPDATE_NOTIFIER=1` stops automatic checks and notices; the commands
above still work. `SIMPLE_OFFLINE=1` stops network checks, `SIMPLE_METERED=1`
stops automatic ones unless `allow_metered` is true (the host has no metered
network query).

## When a notice appears

1. A session evaluates only the **cached** result, and only after its first
   prompt or frame is on screen. Then it may refresh the cache in background.
2. A result is shown only by a *different* session that started after the
   result was durably confirmed. If that order is not proven (clock went back,
   unknown process start, another boot, equal times) nothing is shown.
3. A notice is claimed with an exclusive file before it is printed. Two hosts
   opened together show it once; a crash after the claim consumes it. `status`
   still lists it.

The REPL prints one line on stderr and redraws its prompt; stdout is untouched.
The TUI uses the reserved row below the frame until the next key press. Both
are silent unless the program is a native build running from an SPM store
generation with a terminal on stdin and stdout, no `CI`, and `TERM` not `dumb`.
One-shot commands never check or notify.

## Provider

`portable_provider.spl` reads the installed version from the active generation
and the candidate from the store catalog, using the prerelease policy. Stable
installs are offered stable releases only. `SIMPLE_SPM_UPDATE_FEED=https://...`
adds a feed: `<base>/<pkg>.sdn`, one install descriptor, at most 5 s and
256 KiB, no redirects. A feed can only announce; `--apply` installs what the
local catalog carries.

New owners implement `UpdateProvider` (`src/app/spm/updates/types.spl`).

## State

`<spm config dir>/updates/<hash of owner, package, install root>/`:
`check.sdn`, `choice.sdn`, and one file per claimed notice and check lease.
Deleting the directory is safe; it only forgets results and choices.

## Limits

- The updater is linked into the host. There is no separately loaded update
  module yet, so a missing-module case exists only as an unavailable provider.
- Windows reports no process start time and FreeBSD no boot id here, so
  automatic notices stay off there; the commands work.
- `check-startup-syscall-budget.shs` proves "not before readiness" with strace
  on Linux only. Its REPL row fails where the runtime loads `use lazy` imports
  from source at startup; a native REPL opens no module file.

## Store-installed mobile apps

A phone app links `coordinator.spl` (with `policy`, `state_store`, `types`) into
its engine and supplies its own `UpdateProvider`; the platform code only reports
facts and starts the store's flow. Reference: `src/office/pocket/store_update.spl`
in `ormastes/simple-ide`. Google Play names a build number, not a version, so
build `N` is compared as `N.0.0`. The iOS App Store offers no query, so an iOS
app has no evidence and shows nothing.
