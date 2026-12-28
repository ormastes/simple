#!/usr/bin/env python3
"""Minimal self-contained FAT32 image tool (stdlib only).

Fallback for hosts without mtools (mmd/mcopy/mdir), such as Linux aarch64 CI
workers with mkfs.vfat/mkfs.fat only.

Usage:
  x86_fat32_tool.py mkdir <img[@offset]> <path> [<path> ...]
  x86_fat32_tool.py put   <img[@offset]> <src_file_or_dash> <dst_path>
  x86_fat32_tool.py ls    <img[@offset]> <path>
  x86_fat32_tool.py get   <img[@offset]> <src_path> <dst_file>
"""

import os
import struct
import sys

EOC = 0x0FFFFFFF
EOC_MIN = 0x0FFFFFF8
ATTR_RO = 0x01
ATTR_HIDDEN = 0x02
ATTR_SYSTEM = 0x04
ATTR_VOLUME_ID = 0x08
ATTR_DIR = 0x10
ATTR_ARCHIVE = 0x20
ATTR_LFN = 0x0F


def split_img_offset(spec: str):
    if "@@" in spec:
        path, off = spec.rsplit("@@", 1)
        return path, int(off, 0)
    return spec, 0


def norm_path(p: str):
    if p.startswith("::"):
        p = p[2:]
    p = p.replace("\\", "/")
    return [part for part in p.split("/") if part]


def to_83(name: str) -> bytes:
    if name in (".", ".."):
        return name.encode("ascii").ljust(11, b" ")
    if "." in name:
        base, ext = name.rsplit(".", 1)
    else:
        base, ext = name, ""
    base = base.upper()[:8]
    ext = ext.upper()[:3]
    if not base:
        raise ValueError(f"invalid FAT 8.3 name: {name!r}")
    valid = set("ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!#$%&'()-@^_`{}~")
    for ch in base + ext:
        if ch not in valid:
            raise ValueError(f"invalid FAT 8.3 char {ch!r} in {name!r}")
    return base.encode("ascii").ljust(8, b" ") + ext.encode("ascii").ljust(3, b" ")


def from_83(raw: bytes) -> str:
    base = raw[:8].rstrip(b" ").decode("ascii", errors="replace")
    ext = raw[8:11].rstrip(b" ").decode("ascii", errors="replace")
    return f"{base}.{ext}" if ext else base


def lfn_checksum(short_name: bytes) -> int:
    s = 0
    for b in short_name:
        s = (((s & 1) << 7) + (s >> 1) + b) & 0xFF
    return s


class Fat32:
    def __init__(self, path: str, offset: int = 0, writable: bool = False):
        self.path = path
        self.offset = offset
        self.f = open(path, "r+b" if writable else "rb")
        self.f.seek(offset)
        bpb = self.f.read(512)
        if len(bpb) < 512:
            raise ValueError("image shorter than 512 bytes")
        self.bps = struct.unpack_from("<H", bpb, 11)[0]
        self.spc = bpb[13]
        self.reserved = struct.unpack_from("<H", bpb, 14)[0]
        self.num_fats = bpb[16]
        self.tot_sec32 = struct.unpack_from("<I", bpb, 32)[0]
        self.fat_sz32 = struct.unpack_from("<I", bpb, 36)[0]
        self.root_clus = struct.unpack_from("<I", bpb, 44)[0]
        self.fsinfo_sec = struct.unpack_from("<H", bpb, 48)[0]
        if self.bps == 0 or self.spc == 0 or self.fat_sz32 == 0 or self.root_clus < 2:
            raise ValueError("not a valid FAT32 volume")
        self.cluster_size = self.bps * self.spc
        self.fat_start = self.offset + self.reserved * self.bps
        self.data_start = self.fat_start + self.num_fats * self.fat_sz32 * self.bps
        data_secs = self.tot_sec32 - (self.reserved + self.num_fats * self.fat_sz32)
        self.max_clus = (data_secs // self.spc) + 1  # valid clusters: 2..max_clus

    def close(self):
        self.f.close()

    def _clus_off(self, clus: int) -> int:
        return self.data_start + (clus - 2) * self.cluster_size

    def read_fat(self, clus: int) -> int:
        self.f.seek(self.fat_start + clus * 4)
        return struct.unpack("<I", self.f.read(4))[0] & 0x0FFFFFFF

    def write_fat(self, clus: int, val: int):
        val &= 0x0FFFFFFF
        for i in range(self.num_fats):
            pos = self.fat_start + i * self.fat_sz32 * self.bps + clus * 4
            self.f.seek(pos)
            cur = struct.unpack("<I", self.f.read(4))[0]
            self.f.seek(pos)
            self.f.write(struct.pack("<I", (cur & 0xF0000000) | val))

    def alloc_cluster(self, zero: bool = True) -> int:
        for c in range(2, self.max_clus + 1):
            if self.read_fat(c) == 0:
                self.write_fat(c, EOC)
                if zero:
                    self.f.seek(self._clus_off(c))
                    self.f.write(b"\x00" * self.cluster_size)
                return c
        raise RuntimeError("FAT32 image out of free clusters")

    def chain(self, start: int):
        res = []
        c = start
        seen = set()
        while 2 <= c <= self.max_clus and c not in seen:
            seen.add(c)
            res.append(c)
            nxt = self.read_fat(c)
            if nxt >= EOC_MIN or nxt < 2:
                break
            c = nxt
        return res

    def free_chain(self, start: int):
        for c in self.chain(start):
            self.write_fat(c, 0)

    def read_dir_entries(self, dir_clus: int):
        entries = []
        lfn_parts = {}
        for c in self.chain(dir_clus):
            base = self._clus_off(c)
            self.f.seek(base)
            data = self.f.read(self.cluster_size)
            for off in range(0, len(data), 32):
                ent = data[off : off + 32]
                first = ent[0]
                if first == 0x00:
                    return entries
                if first == 0xE5:
                    lfn_parts = {}
                    continue
                attr = ent[11]
                if attr == ATTR_LFN:
                    order = first & 0x3F
                    raw = ent[1:11] + ent[14:26] + ent[28:32]
                    txt = raw.decode("utf-16le", errors="ignore").split("\x00", 1)[0]
                    lfn_parts[order] = txt
                    continue
                if attr & ATTR_VOLUME_ID:
                    lfn_parts = {}
                    continue
                short = from_83(ent[0:11])
                long_name = "".join(lfn_parts[k] for k in sorted(lfn_parts)) if lfn_parts else short
                lfn_parts = {}
                clus_hi = struct.unpack_from("<H", ent, 20)[0]
                clus_lo = struct.unpack_from("<H", ent, 26)[0]
                size = struct.unpack_from("<I", ent, 28)[0]
                entries.append({
                    "name": long_name,
                    "short": short,
                    "short_raw": ent[0:11],
                    "attr": attr,
                    "clus": (clus_hi << 16) | clus_lo,
                    "size": size,
                    "pos": base + off,
                })
        return entries

    def find_entry(self, dir_clus: int, name: str):
        want = name.upper()
        for e in self.read_dir_entries(dir_clus):
            if e["name"].upper() == want or e["short"].upper() == want:
                return e
        return None

    def _find_dir_slot(self, dir_clus: int) -> int:
        clusters = self.chain(dir_clus)
        for c in clusters:
            base = self._clus_off(c)
            self.f.seek(base)
            data = self.f.read(self.cluster_size)
            for off in range(0, len(data), 32):
                if data[off] in (0x00, 0xE5):
                    return base + off
        nc = self.alloc_cluster(zero=True)
        self.write_fat(clusters[-1], nc)
        return self._clus_off(nc)

    def _write_dir_entry(self, pos: int, name: str, attr: int, clus: int, size: int):
        raw = to_83(name)
        ent = bytearray(32)
        ent[0:11] = raw
        ent[11] = attr
        struct.pack_into("<H", ent, 20, (clus >> 16) & 0xFFFF)
        struct.pack_into("<H", ent, 26, clus & 0xFFFF)
        struct.pack_into("<I", ent, 28, size & 0xFFFFFFFF)
        self.f.seek(pos)
        self.f.write(ent)

    def ensure_dir(self, parts):
        clus = self.root_clus
        for part in parts:
            e = self.find_entry(clus, part)
            if e is not None:
                if not (e["attr"] & ATTR_DIR):
                    raise RuntimeError(f"not a directory: {part}")
                clus = e["clus"]
                continue
            nc = self.alloc_cluster(zero=True)
            base = self._clus_off(nc)
            self._write_dir_entry(base, ".", ATTR_DIR, nc, 0)
            parent = 0 if clus == self.root_clus else clus
            self._write_dir_entry(base + 32, "..", ATTR_DIR, parent, 0)
            slot = self._find_dir_slot(clus)
            self._write_dir_entry(slot, part, ATTR_DIR, nc, 0)
            clus = nc
        return clus

    def put_file(self, dst_parts, data: bytes):
        if not dst_parts:
            raise ValueError("empty destination path")
        parent = self.ensure_dir(dst_parts[:-1])
        name = dst_parts[-1]
        existing = self.find_entry(parent, name)
        if existing is not None:
            if existing["attr"] & ATTR_DIR:
                raise RuntimeError(f"destination is a directory: {name}")
            if existing["clus"] >= 2:
                self.free_chain(existing["clus"])
            slot = existing["pos"]
        else:
            slot = self._find_dir_slot(parent)
        first_clus = 0
        if data:
            prev = 0
            for i in range(0, len(data), self.cluster_size):
                chunk = data[i : i + self.cluster_size]
                nc = self.alloc_cluster(zero=True)
                self.f.seek(self._clus_off(nc))
                self.f.write(chunk)
                if first_clus == 0:
                    first_clus = nc
                else:
                    self.write_fat(prev, nc)
                prev = nc
        self._write_dir_entry(slot, name, ATTR_ARCHIVE, first_clus, len(data))

    def get_file(self, src_parts) -> bytes:
        clus = self.root_clus
        for part in src_parts[:-1]:
            e = self.find_entry(clus, part)
            if e is None or not (e["attr"] & ATTR_DIR):
                raise FileNotFoundError("/".join(src_parts))
            clus = e["clus"]
        e = self.find_entry(clus, src_parts[-1])
        if e is None or (e["attr"] & ATTR_DIR):
            raise FileNotFoundError("/".join(src_parts))
        out = bytearray()
        if e["clus"] >= 2:
            for c in self.chain(e["clus"]):
                self.f.seek(self._clus_off(c))
                out.extend(self.f.read(self.cluster_size))
        return bytes(out[: e["size"]])

    def list_dir(self, parts):
        clus = self.ensure_dir(parts) if parts else self.root_clus
        return self.read_dir_entries(clus)


def main(argv):
    if len(argv) < 4:
        print(__doc__.strip(), file=sys.stderr)
        return 2
    cmd = argv[1]
    img_path, offset = split_img_offset(argv[2])
    if cmd == "mkdir":
        fs = Fat32(img_path, offset, writable=True)
        try:
            for p in argv[3:]:
                fs.ensure_dir(norm_path(p))
        finally:
            fs.close()
    elif cmd == "put":
        if len(argv) != 5:
            print("put requires <img[@offset]> <src_or_dash> <dst>", file=sys.stderr)
            return 2
        src, dst = argv[3], argv[4]
        data = sys.stdin.buffer.read() if src == "-" else open(src, "rb").read()
        fs = Fat32(img_path, offset, writable=True)
        try:
            fs.put_file(norm_path(dst), data)
        finally:
            fs.close()
    elif cmd == "get":
        if len(argv) != 5:
            print("get requires <img[@offset]> <src> <dst>", file=sys.stderr)
            return 2
        src, dst = argv[3], argv[4]
        fs = Fat32(img_path, offset, writable=False)
        try:
            data = fs.get_file(norm_path(src))
        finally:
            fs.close()
        with open(dst, "wb") as out:
            out.write(data)
    elif cmd == "ls":
        fs = Fat32(img_path, offset, writable=False)
        try:
            clus = fs.root_clus
            for part in norm_path(argv[3]):
                e = fs.find_entry(clus, part)
                if e is None or not (e["attr"] & ATTR_DIR):
                    print(f"not found: {argv[3]}", file=sys.stderr)
                    return 1
                clus = e["clus"]
            for e in fs.read_dir_entries(clus):
                raw = e["short_raw"]
                base = raw[:8].decode("ascii", errors="replace").strip()
                ext = raw[8:11].decode("ascii", errors="replace").strip()
                tag = "<DIR>" if (e["attr"] & ATTR_DIR) else str(e["size"])
                print(f"{base:8s} {ext:3s} {tag:>12s} {e['name']}")
        finally:
            fs.close()
    else:
        print(f"unknown command: {cmd}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
