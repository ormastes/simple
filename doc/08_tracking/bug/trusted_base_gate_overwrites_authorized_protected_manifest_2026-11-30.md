# Trusted BASE runner discards an authorized protected manifest

Canonical bug: `trusted_base_gate_overwrites_authorized_protected_manifest_2026_11_30`.
Status: FIXED — verified via SSpec and Python/shell suites (trusted_base_protected_overlay_spec.spl 1/1 PASS / 20/20 unittest OK, trusted_base_gate_selftest_spec.spl 1/1 PASS / 18/18 selftest PASS).
Claim owner: `root-runner-probe/trusted-protected-manifest-20261130`.

Run `46377517175`, job `141708428414`, failed two of 95 required gate rows.
The candidate bootstrap script's LF-normalized SHA-256 was
`efc67048ce1e5c573121f3a87337aca81ecb7a2e51f5ab10f207dec0f1714807`,
but the trusted runner replaced its authorized manifest with BASE's digest
`74b3678dfbbe8d052e78286c9d79ccd95d07b21c63a742ca2f8509ff3087a2a8`.
The separate BASE permission check accepted the explicit label. The unchanged
unified selftest passed 9/9; neither result admits a native compiler.

The observed BASE was `8ba853e70342f3c7de8ddf3720d939cc65dd9112`; the candidate
was `20d41bd8e05edbb539b428263f2c4f690defba0b`. Both used trusted-runner blob
`b85baf73370ac352528db4373cd01d506a6cb76d`. Lines 94–108 of that runner restore
BASE `scripts/check` and `config/check`, then restore only the candidate
private-import baseline. Candidate protected scripts remain in the checked tree.

The repair lane freezes one fetched release snapshot,
`1f33ea9c3966f453277c32b72d58c2315d8b533d`. It permits only the candidate
`bootstrap_protected_scripts.sdn` and its unique ordinary empty seal to cross
the data boundary. BASE still supplies the launcher, dispatcher, gate list,
permission checker, seal policy, hash tools and all checker programs.

The BASE-authored isolated Python parser checks regular unique stage-0 entries,
Git mode/blob identity against the checkout ref, physical/index coherence and
all parent components, including Windows reparse points. Changed protected
inputs also bind to the explicit PR head. The complete BASE path inventory,
banner kinds, syntax shells and other manifest text remain fixed; only digest
fields may change. The manifest, script and seal reads have explicit bounds.
Known protected text follows BASE's CR-removal hash contract so ordinary
`.bat`/`.cmd` CRLF checkout is compatible; Git identity is still exact.

Changed data requires actual authorization from the BASE permission checker,
then BASE's full seal/hash/banner/syntax/path verifier. A no-protected-changes
permission result is insufficient. The normal BASE dispatcher runs afterward
with no skipped rows. Candidate approval fields, checker changes and alternate
policy files confer no authority.

The focused fixture suite uses the real BASE permission, seal, banner and
syntax owners, native installed `xxhsum`, the complete nine-path inventory,
and a small synthetic BASE dispatcher/path sentinel. These fixtures test this
overlay boundary; they do not stand in for the actual PR's 95 gates.

Validation is not yet complete. A setup-only native-hasher output parser defect
was corrected. Local Windows fixture runs then stopped before the new validator:
the unchanged BASE `git worktree add --no-checkout --quiet --detach` exceeded a
45-second Windows Job bound. Its fixture had 21 tracked files, independent local
Git/common/index directories, no ambient Git root controls and no configured
hooks/fsmonitor/template/worktree-config overrides. No security criterion or
native Simple product is claimed PASS from that diagnostic. Raw source, version,
argv, configuration provenance and cleanup receipts remain in the campaign's
external trusted-manifest evidence directory.

The actual required Code Idiom job runs on `ubuntu-24.04`. Full wrapper fixtures
are therefore wired as a new Linux-only step in the already-triggered Bootstrap
Scripts Contract matrix. It uses the existing native xxhsum installation and
process-tree watchdog, retains logs and owner receipts, and leaves all existing
Linux/macOS/Windows checks unchanged. The new suite fails explicitly as BLOCKED
on unsupported hosts rather than reporting a Windows skip as validation. Linux
CI execution is pending candidate approval; no result is inferred from source
review or from the Windows diagnostics.

The repair must first land in trusted BASE through its own reviewed PR. A fresh
candidate event must then select that new BASE. Editing only the blocked
candidate or rerunning an event pinned to the old BASE cannot repair its launcher.
