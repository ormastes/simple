"""Synthetic format/parser fixtures only; never proof of a native crash capture."""
import importlib.util
from pathlib import Path
import struct
import tempfile
import unittest

SPEC = importlib.util.spec_from_file_location("minidump_summary", Path(__file__).with_name("windows-minidump-summary.py"))
summary = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(summary)


class MinidumpSummaryTests(unittest.TestCase):
    def fixture(self):
        data = bytearray(2048)
        struct.pack_into("<4I", data, 0, 0x504D444D, 0xA793, 3, 32)
        for index, values in enumerate(((6, 168, 128), (4, 112, 320), (7, 56, 448))):
            struct.pack_into("<3I", data, 32 + index * 12, *values)
        struct.pack_into("<I", data, 128, 42)
        struct.pack_into("<II", data, 136, 0xC0000005, 0)
        struct.pack_into("<Q", data, 152, 0x140001234)
        struct.pack_into("<I", data, 160, 2)
        struct.pack_into("<2Q", data, 168, 0, 0xDEADBEEF)
        struct.pack_into("<II", data, 288, 256, 512)
        struct.pack_into("<I", data, 320, 1)
        struct.pack_into("<QI", data, 324, 0x140000000, 0x10000)
        struct.pack_into("<I", data, 344, 800)
        struct.pack_into("<H", data, 448, 9)
        struct.pack_into("<I", data, 560, 0x100003)
        struct.pack_into("<Q", data, 664, 0x7FFF1000)
        struct.pack_into("<Q", data, 760, 0x140001234)
        name = r"D:\producer\simple.exe".encode("utf-16-le")
        struct.pack_into("<I", data, 800, len(name))
        data[804:804 + len(name)] = name
        return data

    def inspect(self, data):
        with tempfile.TemporaryDirectory(prefix="minidump-parser-") as directory:
            path = Path(directory) / "synthetic.dmp"
            path.write_bytes(data)
            return summary.inspect_dump(path)

    def test_extracts_real_format_exception_module_rva_and_x64_registers(self):
        result = self.inspect(self.fixture())
        self.assertEqual(result["exception_code"], "0xc0000005")
        self.assertEqual(result["exception_parameters"], ["0x0", "0xdeadbeef"])
        self.assertEqual(result["fault_module"]["rva"], "0x1234")
        self.assertEqual(result["registers"]["rip"], "0x140001234")
        self.assertEqual(result["registers"]["rsp"], "0x7fff1000")
        self.assertEqual(result["stack_unwind"], "unavailable_without_debugger")
        self.assertFalse(result["source_symbols_proven"])

    def test_rejects_bad_header_and_truncated_directory(self):
        data = self.fixture()
        data[:4] = b"BAD!"
        with self.assertRaises(ValueError):
            self.inspect(data)
        with self.assertRaises(ValueError):
            self.inspect(self.fixture()[:100])

    def test_rejects_context_outside_file(self):
        data = self.fixture()
        struct.pack_into("<I", data, 292, 0xFFFFFFFF)
        with self.assertRaisesRegex(ValueError, "range outside"):
            self.inspect(data)

    def test_rejects_excessive_module_count_and_name(self):
        data = self.fixture()
        struct.pack_into("<I", data, 320, 513)
        with self.assertRaisesRegex(ValueError, "module count"):
            self.inspect(data)
        data = self.fixture()
        struct.pack_into("<I", data, 800, 5000)
        with self.assertRaisesRegex(ValueError, "module name"):
            self.inspect(data)

    def test_does_not_invent_module_or_unwind_for_unknown_address(self):
        data = self.fixture()
        struct.pack_into("<Q", data, 152, 0xDEADBEEF)
        result = self.inspect(data)
        self.assertIsNone(result["fault_module"])
        self.assertEqual(result["stack_unwind"], "unavailable_without_debugger")

    def test_does_not_decode_wrong_architecture_as_x64_context(self):
        data = self.fixture()
        struct.pack_into("<H", data, 448, 0)
        result = self.inspect(data)
        self.assertEqual(result["registers"], {})
        self.assertEqual(result["exception_code"], "0xc0000005")


if __name__ == "__main__":
    unittest.main()
