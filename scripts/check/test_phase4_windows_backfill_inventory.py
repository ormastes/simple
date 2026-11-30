"""Byte fixture parser checks; these do not qualify an actual backfill archive."""
import importlib.util
from pathlib import Path
import struct
import unittest

spec = importlib.util.spec_from_file_location(
    "inventory", Path(__file__).with_name("phase4-windows-backfill-inventory.py"))
inventory = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inventory)


def member(name, body):
    header = f"{name:<16}{0:<12}{0:<6}{0:<6}{0:<8}{len(body):<10}`\n".encode()
    return header + body + (b"\n" if len(body) % 2 else b"")


def archive(*items):
    return b"!<arch>\n" + b"".join(items)


def anonymous(version, machine=0x8664):
    return struct.pack("<HHHH", 0, 0xffff, version, machine)


class InventoryTests(unittest.TestCase):
    def test_real_header_forms_and_special_members(self):
        classic = struct.pack("<HHIIIIHH", 0x8664, 0, 0, 0, 0, 0, 0, 0)[:20]
        bigobj = anonymous(2) + bytes(4) + bytes.fromhex("c7a1bad1eebaa94baf20faf66aa4dcb8") + bytes(28)
        payload = b"symbol\0library.dll\0"
        short_import = anonymous(0) + struct.pack("<IIHH", 0, len(payload), 0, 4) + payload
        members, counts = inventory.parse_archive(archive(
            member("/", b"symbols"), member("//", b"longname/\n"),
            member("/SYM64/", b"symbols"), member("a.obj/", classic),
            member("/0", bigobj), member("i.obj/", short_import)))
        self.assertEqual(members, 3)
        self.assertEqual(counts, dict(classic_coff=1, bigobj=1, short_import=1, other=0))

    def test_unknown_anonymous_signature_is_other(self):
        for body in (b"\0\0\xff\xff", anonymous(7) + bytes(48), anonymous(0, 0x7777) + bytes(12)):
            with self.subTest(body=body):
                self.assertEqual(inventory.parse_archive(archive(member("unknown/", body)))[1]["other"], 1)

    def test_malformed_import_rejected(self):
        for body in (anonymous(0), anonymous(0) + bytes(12),
                     anonymous(0) + struct.pack("<IIHH", 0, 2, 0, 0xffff) + b"\0\0"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                inventory.parse_archive(archive(member("bad/", body)))

    def test_truncated_bigobj_rejected(self):
        body = anonymous(2) + bytes(4) + bytes.fromhex("c7a1bad1eebaa94baf20faf66aa4dcb8")
        with self.assertRaisesRegex(ValueError, "bigobj"):
            inventory.parse_archive(archive(member("bad/", body)))

    def test_truncated_header_body_and_padding_rejected(self):
        record = member("odd/", b"abc")
        for data in (b"invalid", archive(record[:59]), archive(record[:-2]),
                     archive(record[:-1]), archive(record[:-1] + b"x")):
            with self.subTest(data=data), self.assertRaises(ValueError):
                inventory.parse_archive(data)


if __name__ == "__main__":
    unittest.main()
