"""Exercise the native disk writer and read its SPM file from the FAT32 image."""

import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile


def unsigned(data, offset, fmt):
    return struct.unpack_from("<" + fmt, data, offset)[0]


def read_spm(path):
    with path.open("rb") as image:
        boot = image.read(512)
        sector_size = unsigned(boot, 11, "H")
        cluster_size = sector_size * boot[13]
        fat_start = sector_size * unsigned(boot, 14, "H")
        fat_bytes = sector_size * unsigned(boot, 36, "I")
        data_start = fat_start + boot[16] * fat_bytes
        root = unsigned(boot, 44, "I")
        assert sector_size == 512 and cluster_size > 0, "Invalid FAT32 geometry"

        def cluster_contents(cluster):
            visited = set()
            while 2 <= cluster < 0x0FFFFFF8:
                assert cluster not in visited, "Cyclic FAT32 chain"
                assert cluster * 4 < fat_bytes, "Cluster outside the FAT"
                visited.add(cluster)
                image.seek(data_start + (cluster - 2) * cluster_size)
                block = image.read(cluster_size)
                assert len(block) == cluster_size, "Truncated cluster"
                yield block
                image.seek(fat_start + cluster * 4)
                cluster = unsigned(image.read(4), 0, "I") & 0x0FFFFFFF
            assert cluster >= 0x0FFFFFF8, "Unterminated FAT32 chain"

        def find_entry(directory, name, directory_expected):
            for block in cluster_contents(directory):
                for offset in range(0, len(block), 32):
                    entry = block[offset : offset + 32]
                    if entry[0] == 0:
                        return None
                    if entry[:11] != name:
                        continue
                    assert bool(entry[11] & 0x10) == directory_expected, name
                    first = (unsigned(entry, 20, "H") << 16) | unsigned(entry, 26, "H")
                    return first, unsigned(entry, 28, "I")
            return None

        usr = find_entry(root, b"USR        ", True)
        assert usr is not None, "/usr was not written"
        bin_entry = find_entry(usr[0], b"BIN        ", True)
        assert bin_entry is not None, "/usr/bin was not written"
        spm = find_entry(bin_entry[0], b"SPM        ", False)
        if spm is None:
            return None
        first_cluster, size = spm
        payload = b"".join(cluster_contents(first_cluster))
        assert size <= len(payload) < size + cluster_size, "SPM size and FAT chain disagree"
        return payload[:size]


def main():
    repo = Path(__file__).resolve().parents[3]
    compiler = shutil.which("cc") or shutil.which("clang")
    assert compiler, "A host C compiler is required"
    with tempfile.TemporaryDirectory(prefix="simpleos-spm-readback-") as directory:
        stage = Path(directory)
        writer = stage / ("make-os-disk.exe" if os.name == "nt" else "make-os-disk")
        subprocess.run(
            [compiler, "-std=c99", "-Wall", "-Wextra", "-Werror",
             repo / "scripts/os/make_os_disk.c", "-o", writer],
            check=True,
        )
        spm = stage / "spm"
        payload = b"SPM fixture\n" + bytes(range(256)) * 129
        spm.write_bytes(payload)
        kernel = stage / "kernel.elf"
        kernel.write_bytes(b"host fixture only\n")
        image = stage / "disk.img"
        args = [writer, image, "x86_64", "64", kernel, "fs-exec"]
        env = {name: value for name, value in os.environ.items() if not name.startswith("SIMPLEOS_")}
        font = stage / "font.ttf"
        font.write_bytes(b"font fixture\n")
        source = (repo / "scripts/os/make_os_disk.c").read_text(encoding="utf-8")
        for key in re.findall(r'"(SIMPLEOS_FONT_ASSET_[A-Z]+)"', source):
            env[key] = str(font)
        subprocess.run(args, cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
        assert read_spm(image) is None, "Unexpected SPM entry without a payload"
        env["SIMPLEOS_SPM_BINARY"] = str(spm)
        subprocess.run(args, cwd=repo, env=env, check=True, stdout=subprocess.DEVNULL)
        assert read_spm(image) == payload, "Disk SPM payload differs from the input bytes"
        env["SIMPLEOS_SPM_BINARY"] = str(stage)
        refused = subprocess.run(args, cwd=repo, env=env, capture_output=True, check=False)
        assert refused.returncode != 0 and b"bounded regular payload" in refused.stderr, refused.stderr
    print("PASS SimpleOS FAT32 SPM optional entry and byte-exact readback")


if __name__ == "__main__":
    main()
