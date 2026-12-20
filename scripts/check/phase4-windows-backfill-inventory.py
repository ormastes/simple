"""Inventory emitted archive bytes, without interpreting vendored source."""
from pathlib import Path
import re
import struct
import sys


def parse_archive(data):
    """Return raw member counts; unknown anonymous signatures stay unclassified."""
    if data[:8] != b"!<arch>\n":
        raise ValueError("expected regular static archive")
    counts = dict(classic_coff=0, bigobj=0, short_import=0, other=0)
    offset = 8
    members = 0
    bigobj_class = bytes.fromhex("c7a1bad1eebaa94baf20faf66aa4dcb8")
    while offset < len(data):
        header = data[offset:offset + 60]
        if len(header) != 60 or header[58:60] != b"`\n":
            raise ValueError("invalid archive member header")
        size = int(header[48:58])
        if size < 0:
            raise ValueError("negative archive member size")
        body = data[offset + 60:offset + 60 + size]
        if len(body) != size:
            raise ValueError("truncated archive member")
        if size % 2 and data[offset + 60 + size:offset + 61 + size] != b"\n":
            raise ValueError("missing or invalid archive padding")
        name = header[:16].decode("ascii").strip()
        if name not in ("/", "//", "/SYM64/"):
            members += 1
            if body[:4] == b"\x00\x00\xff\xff":
                kind = "other"
                if len(body) >= 8:
                    version, machine = struct.unpack_from("<HH", body, 4)
                    if version == 2 and body[12:28] == bigobj_class:
                        if len(body) < 56 or machine not in (0x8664, 0x14c, 0xaa64):
                            raise ValueError("malformed bigobj header")
                        kind = "bigobj"
                    elif version == 0 and machine in (0x8664, 0x14c, 0xaa64):
                        if len(body) < 20:
                            raise ValueError("truncated short import header")
                        payload_size = struct.unpack_from("<I", body, 12)[0]
                        type_info = struct.unpack_from("<H", body, 18)[0]
                        payload = body[20:]
                        if (payload_size != len(payload) or type_info >> 5
                                or type_info & 3 > 2 or (type_info >> 2) & 7 > 4
                                or not payload.endswith(b"\0") or payload.count(b"\0") < 2):
                            raise ValueError("malformed short import record")
                        kind = "short_import"
            elif len(body) >= 20 and struct.unpack_from("<H", body)[0] in (0x8664, 0x14c, 0xaa64):
                kind = "classic_coff"
            else:
                kind = "other"
            counts[kind] += 1
        offset += 60 + size + size % 2
    return members, counts


def main():
    out = Path(sys.argv[1])
    members, counts = parse_archive((out / "libsimple_compiler_backfill.a").read_bytes())
    text = (out / "coff-headers-sections.txt").read_text(encoding="utf-8", errors="replace")
    sections = re.findall(r"^\s*Name: (\S+)", text, flags=re.MULTILINE)
    startup = sorted({s for s in sections if s.startswith((".CRT", ".ctors", ".dtors", ".init", ".fini", ".tls"))})
    providers = (out / "defined-providers.txt").read_text(encoding="utf-8", errors="replace").splitlines()
    lines = ["schema: phase4-raw-coff-inventory-v1", f"archive_members: {members}"]
    lines += [f"{key}: {value}" for key, value in counts.items()]
    lines += [f"defined_provider_lines: {len(providers)}", f"startup_section_kinds: {len(startup)}"]
    lines += [f'startup_section_{i}: "{s}"' for i, s in enumerate(startup)]
    lines += ["capsule_admitted: false"]
    (out / "inventory.sdn").write_text("\n".join(lines) + "\n", encoding="utf-8")
    if members == 0 or counts["classic_coff"] + counts["bigobj"] == 0:
        raise ValueError("archive contains no COFF object providers")


if __name__ == "__main__":
    main()
