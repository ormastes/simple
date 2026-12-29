---
name: app-store-publish
description: Register developer accounts and publish apps on Google Play, the Apple App Store and TestFlight, Microsoft Store and other stores. Use for account signup or recovery, store fees and verification, signing keys, listings, test tracks, review submission, or a direct APK, DMG or installer download.
---

# App store publishing

The procedure and the dated store facts live in SPipe. Read both first:

- `.spipe/spipe/plugin/skills/app-store-publish/SKILL.md`
- `.spipe/spipe/wiki/app_store_publishing.md`

When the pinned SPipe commit is older than the skill, read them without moving
the pin (the pin has its own qualification):

```bash
git -C .spipe/spipe fetch origin main
git -C .spipe/spipe show origin/main:plugin/skills/app-store-publish/SKILL.md
git -C .spipe/spipe show origin/main:wiki/app_store_publishing.md
```

The owner alone enters credentials, documents, payments and legal answers. Ask
before the first upload, before review submission and before public release.

In this repository:

- Signed mobile build: `spm app pack --release` (`src/app/package/mobile_cli.spl`).
- Update notices of installed apps: `doc/07_guide/app/spm/app_updates.md`.
- Device guides: `doc/07_guide/platform/mobile/`.
- Simple Office: `ormastes/simple-ide`, `platform/mobile/tauri/README.md` and
  `packages/simple-office/store/`.
