# Windows RC1 additive package evidence preflight

Status: source-authored, regressions unrun. No build, qualification, admission,
tag mutation, upload or publication occurred in this lane.

Explicit read-only route:
`simple release windows-local-check --artifact-profile=canonical-spk-v1` plus the
existing registered-session, candidate version/attempt/state digest,
`--artifact-target=x86_64-pc-windows-msvc` and artifact-directory options.
The separate registered-session `--target` remains the Git target ref. Duplicate
claims, missing artifact targets, or non-MSVC artifact targets are refused. The same existing source-session and candidate-HEAD
gates run first. Omitting the option invokes the unchanged legacy six-role check;
unknown profile values fail. There is no second admission record.

The new profile's exact ordered artifacts.sha256 retains the six existing roles
and appends:

- simple-1.0.0-rc.1-phase4-x86_64-pc-windows-msvc-release.spk
- simple-1.0.0-rc.1-phase4-x86_64-pc-windows-msvc-release.spk.release.sdn

Its first six actual checksum lines pass through the existing legacy checker.
Both additional actual observed digests must match their exact records; extra,
missing, reordered or CRLF-normalized records are errors. qualification.json
remains outside that manifest because it already binds the manifest digest.

Persisted candidate/admission and promotion checks remain authoritative. The
profile reuses the existing required-Windows support check, admitted support
digest and exact qualification-receipt digest. The admitted artifact-manifest
hash must match the eight-role physical file. Adding these artifacts after an
admission cannot succeed: select a fresh candidate attempt before creating its
immutable admission, or use an unadmitted attempt. No old manifest is rewritten.

The archive is hashed in64KiB windows through a retained nofollow regular-file
owner and the pure incremental SHA implementation, with identity checks and
closure on every result. No full archive array is allocated. Sidecar bytes are
bounded by the existing1MiB schema limit, hashed as actually persisted (including
any chosen final LF), and decoded through the shared release-sidecar owner.

The profile requires exactly one sidecar artifact matching the observed archive
digest/length and official compiler identity. Expected SemVer, package lifecycle
epoch and compiler ABI come from the same bounded release/version.sdn bytes whose
hash is bound by persisted admission, using the existing version authority's
parser. The selected profile fixes distribution/release, Windows x86_64 MSVC,
explicit x86_64 CPU baseline and simple-bootstrap-phase/1 Phase4; it refuses
additional unselected libc/runtime/plugin compatibility dimensions. These labels
bind admitted metadata; the name/phase field does not itself prove bootstrap.
Create-once candidate state is rechecked after physical evidence validation.

Deliberate evidence boundary: this is an exact admitted file/sidecar check. It
does not decode the .spk, inspect its embedded descriptor/producer lineage, run
its binaries, reinstall it, execute tests, prove a runtime closure, or evaluate
the truth of qualification.json again. The trusted pre-admission verifier must
already have qualified these exact bytes with all Windows-required bootstrap,
whole-test, product and tool receipts. The profile verifies the persisted
admission/qualification hash bindings only. Its return value is a point-in-time
read-only preflight, not a reservation or authority to alter/publish those files;
the existing exact-byte promoter remains responsible for final physical bytes.

The packaged preflight now delegates to
`plan_windows_rc1_packaged_artifact_promotion`, which returns a typed
`WindowsRc1PromotionEvidence` on the same successful read-only path. The
observation carries the candidate identity, commit and persisted state digest,
admitted checksum-manifest and qualification receipt digests, eight ordered
artifact names and observed SHA-256 digests, and the observed .spk length.
It reuses the persisted admission and version/profile gates above. It does
not introduce a new approval authority.

`verify_windows_rc1_staged_promotion` repeats the complete physical preflight
over an independently staged inventory, verifies the same explicit persisted
state digest and compares the resulting observation with the selected one.
The physical SSpec covers missing admission, exact staged copies, stale state,
incomplete observations and same-length artifact substitution with original
bytes preserved. No remote release mutation occurs. The caller still needs a
protected, independently owned staging root and must keep the verified bytes
stable through any later authorized consumption; the observation retains no file
handles and is not an upload token. The consumer must select only the recorded
artifact names and the separately bound checksum and qualification files. This
verification does not enumerate or approve unselected staging entries. Runtime
execution of the new scenario is deferred pending an admitted FullCLI.

Root owns the packer/streamed-descriptor LF compatibility correction separately.
That runtime interoperability gate is not bypassed by this evidence-only profile.
The public GitHub redirect provider likewise retains its separate runtime gate.

Focused SSpec covers role preservation, exact records, sidecar identity/host/
phase/ABI/epoch/digest/length refusals and persisted-LF hashing. The standalone
diagnostic covers checksum/profile guards. The RC.71 interpreter stopped before
those assertions with `E-SFFI-MUTEX-001` because `rt_mutex_new` returned no
handle. The native Windows guard probe built from diagnostic overlay
`e40f7cbc05d` passed the ordered checksum and profile assertions. Its executable
SHA-256 is
`c218217a944e8721184b45b2dc16d39ed2d7336fbe6c49d5ae54d6a451b3965a`.
This probe exercises the checksum and profile guards. Full Windows package
qualification still needs an actual admitted candidate and installed runtime closure.

The independent [signed compiler install fixture](../../../test/fixtures/pkg/verify_compiler_registry_install.py)
installed a 63,222,724-byte canonical compiler archive from a local fixture
registry. Its archive SHA-256 is
`55665aa207e6f23289f240c35a57de7b64a9939f24d87cc22c4ed53c3d44b6b7`.
The installed executable retained the original Windows RC.71 SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`,
reported `Simple v1.0.0-rc.1`, and ran a committed `src/hello.spl` in a
fresh Git project without a `SIMPLE_LIB` override. The fixture includes the
compiler and its notice files. Full compiler and stdlib closure, non-Git
launch, candidate admission, and release promotion require separate evidence.

Canonical preflight now opens and verifies the complete retained ten-file batch
through the shared owner before closing it and reporting success; the CLI
requires the admitted source HEAD and active registered release session first.
A path-only hash observation is not sufficient for this profile. Legacy
six-role checks retain their existing behavior with the explicit artifact
target option. This is still a read-only preflight: its successful status
never means that a remote draft was uploaded, verified or published.
