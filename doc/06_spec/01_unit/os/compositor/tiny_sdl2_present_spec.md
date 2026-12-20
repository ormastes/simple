# Tiny hosted presentation — manual acceptance companion

Executable spec: `test/01_unit/os/compositor/tiny_sdl2_present_spec.spl`.
Selected native program: `test/fixtures/rendering/tiny_hosted_present/main.spl`.

| Contract | Oracle |
|---|---|
| Provider-free admission | Invalid shape, overflow, insufficient pixel or damage capacity, missing generation all reject |
| Optional composition | Tiny core does not import the host adapter; selected adapter implements TinyPresentPortV1 and uses the existing no-GC window SFFI |
| Live ARGB/RGB565 submission | SDL dummy returns success; exact packed RGBA words match the rendered colors |
| Transaction and failure | Unopened and duplicate begin, excessive damage, malformed receipt, resize during frame and destroyed generation reject |
| Resize ownership | Caller resizes; old adapter rejects, newly bounded adapter binds; caller destroys and quits |

Actual native diagnostic runs the selected program under SDL dummy. This is
software-surface submission, not physical presentation or OS input delivery.
The live provider-refusal status branch is mapped by the adapter but not forced
after all admission checks succeed. Integrated SSpec remains pending current
admitted runner.
