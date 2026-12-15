# Stage4 pure family admission

The Linux AArch64 Stage4 linker consumes a reviewed, immutable set of runtime family archives. The issuer must independently build or audit each archive from the selected revision, verify each member's Simple source origin, check target and ABI, and exclude first-party C, Rust, compiler backfill, thin archives and external members. The trusted launcher must select the reviewed policy digest and full revision itself, isolate the build paths, and prevent changes to the snapshot directory until projection ends. Signing the policy is one way to convey that approval. An ambient environment variable or a receipt supplied by an untrusted archive producer cannot grant it.

## Inputs

Use `SIMPLE_RUNTIME_OWNER=simple` and the canonical renderer for `simple-runtime-owner-policy/v1`, with optional final LF. Set the default and every family owner to `simple` and the ABI to `v1-legacy-rt`. Allow only unique family IDs and regular archive basenames. Use absolute paths without trailing separators for `SIMPLE_RUNTIME_OWNER_POLICY`, `SIMPLE_RUNTIME_FAMILY_ARCHIVE_DIR` and `SIMPLE_RUNTIME_OWNER_RECEIPT_DIR`. The launcher sets `SIMPLE_STAGE4_PURE_POLICY_SHA256` to the reviewed policy's exact SHA-256 and `SIMPLE_BOOTSTRAP_SOURCE_REV` to the selected 40-character commit ID. Both are lowercase hexadecimal. Leave `SIMPLE_RUNTIME_OWNER_ALLOW_MISSING_ARCHIVES` unset or set it to zero.

The existing migration receipt identifies retired operations and the performance receipt describes measurements. Neither binds archive bytes and source revision. Each family therefore requires the following canonical SDN file named `<receipt_sha256>.sdn`, hashed over the exact UTF-8 bytes with LF separators and one terminal LF. Replace angle-bracket fields with the applicable values.

```sdn
schema: "simple-stage4-pure-family/v1"
family_id: "<family_id>"
owner: "simple"
abi_gen: "v1-legacy-rt"
target: "aarch64-unknown-linux-gnu"
source_revision: "<full-commit-id>"
provider_archive: "<basename>.a"
archive_sha256: "<sha256-of-archive-bytes>"
provenance: "pure-simple-source"
```

## Consumer obligations

The launcher must supply stable regular files. The reader rejects symlinks at the final component and caps the policy at 1 MiB, each regular archive at 256 MiB, and all distinct archive snapshots together at 1 GiB. Each receipt must match the reconstructed byte length exactly. Reads stop after a single excess byte, even when a file grows. The reader writes the measured archive bytes into a private snapshot and checks its size before hashing. The native bounded reader temporarily holds a raw buffer and a packed byte array for one archive.

`compiler.backend.stage4_pure_family_admission.stage4_admit_pure_families_v1` takes the target, ordered resolved archive paths and a fresh directory name under a private existing parent. It snapshots each distinct archive, checks regular archive magic, and reconstructs every family receipt against the hash of the copy. The first family using a shared archive supplies its label. The returned tuple contains labels, private paths and the policy digest. The caller must retain the digest in the link profile, validate archive members and transitive runtime symbol ownership, link only the admitted projection and remove the private directory on all exits. Failure cannot fall back to a legacy owner. The reader alone does not inspect object code or establish producer authority.

The isolated fixture in `test/02_integration/compiler/stage4_pure_family_admission/main.spl` tests receipt and snapshot handling using synthetic bytes in its own working directory. It cannot authorize a production link.
