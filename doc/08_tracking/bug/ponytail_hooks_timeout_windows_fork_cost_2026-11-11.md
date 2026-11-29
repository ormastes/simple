# Windows ponytail hooks in live Claude Code

Status remains `fix-implemented-verification-pending`.

Claude Code 2.1.318 for Windows dispatched both release hooks through an
actual SessionStart and UserPromptSubmit lifecycle. The scripts and their hook
configuration came from release commit
`d53804f66a0bb3fd93378a5b00d6794a6829a70e` and matched
`11e274c9e528c6740ea5ddf2b6f09e7474e241fd` at all three paths. The
release configuration sources both scripts and grants each 30 seconds.
The original Windows incident used a 5-second limit.

Each test began with a separate session at level `lite`. Times are host
observations between matching hook-started and hook-response events from
the live Claude event stream.

| Prompt case | Hook | Started (ms) | Response (ms) | Elapsed (ms) | Exit |
|---|---|---:|---:|---:|---:|
| Ordinary | SessionStart | 1239 | 1404 | 165 | 0 |
| Ordinary | UserPromptSubmit | 1537 | 3036 | 1499 | 0 |
| Stop ponytail | SessionStart | 2149 | 3608 | 1459 | 0 |
| Stop ponytail | UserPromptSubmit | 3714 | 3908 | 194 | 0 |

Both startups emitted the `lite` banner. The ordinary prompt produced no
hook output and preserved `lite`. The stopping prompt emitted
`PONYTAIL MODE OFF` and persisted `off`. All four release hooks completed
within the original 5-second limit and the current 30-second limit.

The fixture used isolated project and Claude configuration directories.
A separate fixture hook blocked each model turn with exit 2, and both
transcripts contained no assistant response.

The event transcript SHA-256 digests are
`6613d1acbabbc52a7e97945d31e9b1965e80285edd62fc29a1e9ac7e6264c93f`
for the ordinary prompt and
`b5d1ee433287708dfb483e798a6391bf6cffa92828fd6db8b132bcb809b0b227`
for the stopping prompt.

The live host check passed. Dedicated executable reproducer and prevention
specs are still required for formal BugDB closure.
