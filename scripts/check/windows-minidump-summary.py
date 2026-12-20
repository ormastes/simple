#!/usr/bin/env python3
"""Bounded exception/module/context extraction; never invents an unwound stack."""
import argparse
import json
from pathlib import Path
import struct


def inspect_dump(path):
    size = path.stat().st_size
    with path.open("rb") as stream:
        def read(offset, length):
            if offset < 0 or length < 0 or length > 65536 or offset + length > size:
                raise ValueError("minidump range outside bounded file")
            stream.seek(offset)
            value = stream.read(length)
            if len(value) != length:
                raise ValueError("truncated minidump")
            return value

        header = read(0, 32)
        signature, version, count, directory = struct.unpack_from("<4I", header)
        if signature != 0x504D444D or (version & 0xffff) != 0xA793 or count > 128:
            raise ValueError("unsupported minidump header or stream count")
        streams = {}
        for index in range(count):
            kind, length, offset = struct.unpack("<3I", read(directory + index * 12, 12))
            if kind in streams:
                raise ValueError("duplicate minidump stream")
            if offset + length > size:
                raise ValueError("minidump stream outside file")
            streams[kind] = (offset, length)
        if 6 not in streams or streams[6][1] < 168 or 4 not in streams:
            raise ValueError("missing exception or module stream")
        exception = read(streams[6][0], 168)
        thread = struct.unpack_from("<I", exception)[0]
        code, flags = struct.unpack_from("<II", exception, 8)
        address = struct.unpack_from("<Q", exception, 24)[0]
        parameter_count = struct.unpack_from("<I", exception, 32)[0]
        if parameter_count > 15:
            raise ValueError("invalid exception parameter count")
        parameters = [hex(struct.unpack_from("<Q", exception, 40 + index * 8)[0]) for index in range(parameter_count)]
        module_offset, module_length = streams[4]
        module_count = struct.unpack("<I", read(module_offset, 4))[0]
        if module_count > 512 or 4 + module_count * 108 > module_length:
            raise ValueError("invalid or excessive module count")
        fault_module = None
        for index in range(module_count):
            module = read(module_offset + 4 + index * 108, 108)
            base, image_size = struct.unpack_from("<QI", module)
            if base <= address < base + image_size:
                name_offset = struct.unpack_from("<I", module, 20)[0]
                name_length = struct.unpack("<I", read(name_offset, 4))[0]
                if name_length > 4096 or name_length % 2:
                    raise ValueError("invalid or excessive module name")
                name = read(name_offset + 4, name_length).decode("utf-16-le", errors="strict")
                if fault_module is not None:
                    raise ValueError("overlapping fault module ranges")
                fault_module = {"path": name, "base": hex(base), "rva": hex(address - base)}
        result = {"schema": "windows-native-minidump-summary/1", "dump_bytes": size,
                  "thread_id": thread, "exception_code": hex(code), "exception_flags": hex(flags),
                  "exception_address": hex(address), "exception_parameters": parameters,
                  "fault_module": fault_module, "stack_unwind": "unavailable_without_debugger",
                  "source_symbols_proven": False, "registers": {}}
        context_length, context_offset = struct.unpack_from("<II", exception, 160)
        architecture = struct.unpack("<H", read(streams[7][0], 2))[0] if 7 in streams and streams[7][1] >= 2 else None
        if architecture == 9 and context_length >= 256:
            context = read(context_offset, 256)
            context_flags = struct.unpack_from("<I", context, 48)[0]
            if context_flags & 0x100000 and context_flags & 3 == 3:
                for name, offset in (("rax", 120), ("rcx", 128), ("rdx", 136), ("rbx", 144),
                                     ("rsp", 152), ("rbp", 160), ("rsi", 168), ("rdi", 176),
                                     ("r8", 184), ("r9", 192), ("r10", 200), ("r11", 208),
                                     ("r12", 216), ("r13", 224), ("r14", 232), ("r15", 240), ("rip", 248)):
                    result["registers"][name] = hex(struct.unpack_from("<Q", context, offset)[0])
        return result


def sdn(value, indent=0):
    lines = []
    for key, item in value.items():
        if isinstance(item, dict) and item:
            lines.append(" " * indent + key + ":")
            lines.extend(sdn(item, indent + 2))
        else:
            lines.append(" " * indent + key + ": " + json.dumps(item, ensure_ascii=True))
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    if args.evidence.exists():
        raise SystemExit("refusing to overwrite existing crash summary")
    try:
        summary = inspect_dump(args.dump)
    except (OSError, ValueError, struct.error, UnicodeError) as failure:
        summary = {"schema": "windows-native-minidump-summary/1", "capture_status": "FAIL", "failure": str(failure)}
        args.evidence.write_text("\n".join(sdn(summary)) + "\n", encoding="utf-8")
        return 1
    args.evidence.write_text("\n".join(sdn(summary)) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
