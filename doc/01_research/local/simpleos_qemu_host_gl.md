# SimpleOS QEMU host GL preflight

On 2026-12-20 the Ubuntu Noble arm64 host with NVIDIA Thor driver 595.78
exposed a VirtIO GL controller to three paused QEMU machines. The usable
render node ran **llvmpipe**, a CPU renderer. This qualifies host device
creation only. Guest driver negotiation, frame presentation, hardware
acceleration, Vulkan and guest performance remain unverified.

| Machine | QMP query-pci vendor/device | Exit after QMP quit |
|---|---|---|
| x86_64 q35 | 1af4:1050 | 0 |
| aarch64 virt | 1af4:1050 | 0 |
| riscv64 virt | 1af4:1050 | 0 |

## Local package overlay

Run these blocks in one Bash shell from the checkout. Use an empty scratch
directory. The existing Simple QEMU cache supplies firmware and runtime
libraries. This run used qemu-system-data 8.2.2+ds-0ubuntu1.18, seabios
1.16.3-2, ipxe-qemu, libpmem1, libdaxctl1, libndctl6, libslirp0, liburing2
and libaio1t64 from that cache. The host supplies its graphics drivers,
GBM, EGL, GL, Python 3 and a C compiler with libgbm-dev, libegl-dev and
libgl-dev. The account needs read/write access to the chosen DRM node.

```bash
set -eu
cache="$HOME/.cache/simple/storage/toolchains/qemu/root/usr"
test -d "$cache/share/qemu"
mkdir -p build/rel100-os-dec20
cd "$(mktemp -d build/rel100-os-dec20/gl.XXXXXX)"
version=1:8.2.2+ds-0ubuntu1.20
apt-get download qemu-system-{arm,x86,misc,common,gui,modules-opengl}="$version" \
    libvirglrenderer1=1.0.0-1ubuntu2
for package in *.deb; do dpkg-deb -x "$package" root; done
export QEMU_MODULE_DIR="$PWD/root/usr/lib/aarch64-linux-gnu/qemu"
export LD_LIBRARY_PATH="$PWD/root/usr/lib/aarch64-linux-gnu:$cache/lib/aarch64-linux-gnu"
```

Keep the six QEMU packages at the same revision. If the Ubuntu archive
rotates the pinned build, record the replacement version and requalify it.
The original cache lacked GL modules. Its wrappers also omitted
QEMU_MODULE_DIR, hiding even the available 2D GPU modules.

## Check the renderer

The following standalone GBM probe reads GL_RENDERER for the same node
used by QEMU. It samples the host independently of the guest.

```bash
cc -x c - -o renderer -lgbm -lEGL -lGL <<'C'
#include <gbm.h>
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GL/gl.h>
#include <fcntl.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    int fd = open(argv[1], O_RDWR);
    if (fd < 0) return 1;
    struct gbm_device *device = gbm_create_device(fd);
    if (!device) return 1;
    EGLDisplay display = eglGetPlatformDisplay(EGL_PLATFORM_GBM_KHR, device, NULL);
    if (!eglInitialize(display, NULL, NULL)) return 2;
    if (!eglBindAPI(EGL_OPENGL_API)) return 3;
    EGLContext context = eglCreateContext(display, EGL_NO_CONFIG_KHR, EGL_NO_CONTEXT, NULL);
    if (!context || !eglMakeCurrent(display, EGL_NO_SURFACE, EGL_NO_SURFACE, context))
        return 3;
    puts((const char *)glGetString(GL_RENDERER));
}
C
for node in /dev/dri/renderD*; do
    echo "$node"
    timeout 5 ./renderer "$node" || echo "probe exit $?"
done
```

D128 returned `llvmpipe (LLVM 20.1.2, 128 bits)`. D129 and D130 failed at
eglInitialize (exit 2), and QEMU reported EGL_NOT_INITIALIZED on both.
Forcing GBM_BACKEND=nvidia-drm and the NVIDIA EGL vendor JSON also failed
at initialization on all three. Recheck node assignments on each host.

## Assert controller enumeration

Use the working render node. On this build, probing only
`-device virtio-gpu-gl-pci,help` failed with undefined symbol
`qemu_egl_display`. Initializing the EGL display as part of a real machine
launch succeeded. The bounded probe uses QMP's JSON wire format.

```bash
node=/dev/dri/renderD128
for arch in aarch64 riscv64 x86_64; do
    machine=virt
    if [ "$arch" = x86_64 ]; then machine=q35; fi
    timeout 5 "root/usr/bin/qemu-system-$arch" -M "$machine" -nodefaults -S \
        -L "$cache/share/qemu" -L "$cache/share/seabios" -L "$cache/lib/ipxe/qemu" \
        -display "egl-headless,rendernode=$node" -device virtio-gpu-gl-pci \
        -qmp stdio > "$arch.qmp" 2> "$arch.stderr" <<'QMP'
{"execute":"qmp_capabilities"}
{"execute":"query-pci"}
{"execute":"quit"}
QMP
    python3 - "$arch.qmp" <<'PY'
import json, sys
with open(sys.argv[1]) as stream:
    messages = [json.loads(line) for line in stream]
if any("error" in message for message in messages):
    raise SystemExit("QMP error")
buses = next(message["return"] for message in messages if isinstance(message.get("return"), list))
ids = [device["id"] for bus in buses for device in bus["devices"]]
if not any(item["vendor"] == 0x1af4 and item["device"] == 0x1050 for item in ids):
    raise SystemExit("missing VirtIO GPU")
print(sys.argv[1], "1af4:1050")
PY
done
```

The GL backend uses virglrenderer for guest OpenGL. Venus needs additional
Vulkan support, host memory and blob resources. A later guest run should
capture negotiated features, a submitted frame and observed pixels, and
report the renderer alongside timings. Keep software and hardware results
separate. [QEMU VirtIO GPU documentation](https://www.qemu.org/docs/master/system/devices/virtio/virtio-gpu.html)
