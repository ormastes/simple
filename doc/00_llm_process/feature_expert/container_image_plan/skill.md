# Feature Expert — Container image plan

## Role

Own the client half of the SHS image build (DBC-012): a recipe becomes one canonical,
digest-bound plan and one USTAR context. Planning builds, starts and sends nothing.

## Feature Links

- Contract: `src/lib/common/contracts/container/image_build_plan_v1.spl`
- Packer and CLI: `src/app/container_packaging/image_plan.spl` (`simple container image-plan <recipe>`)
- Example: `examples/10_tooling/container_image/` (`build.shs`, `image.sdn`)
- Specs: `test/01_unit/lib/common/contracts/container/image_build_plan_v1_spec.spl`,
  `test/01_unit/app/container_packaging/image_plan_spec.spl`,
  `test/02_integration/app/container_packaging/shs_image_plan_spec.spl` (golden digest)

## Contract

- The plan digest is the SHA-256 of the canonical text, which ends with one newline.
- Only the recipe and the raw bytes of the listed files reach the plan. Host modes, folder,
  environment and row order do not. A changed line ending in a listed file changes the digest.
- `linux/amd64` only. At most 256 files and 8 MiB of context. Paths are ASCII, at most 100 bytes.
- `runtimeDigest` names the Simple binary that the builder installs as `/usr/local/bin/simple`.

## Traps

- The recipe's `files` is a named table, and modes must be quoted (`"0644"`): a bare `0644` is a number.
- The CLI runs the packer from source with a path relative to the checkout root, so that the packer
  stays out of the CLI's import closure. Run it from the root.
- An interpreted `src/app/cli/main.spl` refuses every command (no backend composition). The SHS spec
  therefore starts `image_plan.spl` itself; the dispatcher branch needs a built CLI to be exercised.
- Changing the example's files changes the golden digest in the SHS spec.
