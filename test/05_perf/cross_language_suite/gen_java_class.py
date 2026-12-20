#!/usr/bin/env python3
"""Generate a valid Java 8 (major=52) BenchLoader.class file without javac.

Computes 100,000 Park-Miller LCG steps:
    s = 1234567L
    for (int i = 0; i < 100000; i++) s = (s * 48271L) % 2147483647L;
    System.out.println("loader_ok=" + s);
"""

import os
import struct
import sys


def cp_utf8(s: str) -> bytes:
    b = s.encode("utf-8")
    return b"\x01" + struct.pack(">H", len(b)) + b


def cp_int(v: int) -> bytes:
    return b"\x03" + struct.pack(">i", v)


def cp_long(v: int) -> bytes:
    return b"\x05" + struct.pack(">q", v)


def cp_class(name_idx: int) -> bytes:
    return b"\x07" + struct.pack(">H", name_idx)


def cp_string(utf8_idx: int) -> bytes:
    return b"\x08" + struct.pack(">H", utf8_idx)


def cp_fieldref(cls_idx: int, nat_idx: int) -> bytes:
    return b"\x09" + struct.pack(">HH", cls_idx, nat_idx)


def cp_methodref(cls_idx: int, nat_idx: int) -> bytes:
    return b"\x0a" + struct.pack(">HH", cls_idx, nat_idx)


def cp_nat(name_idx: int, desc_idx: int) -> bytes:
    return b"\x0c" + struct.pack(">HH", name_idx, desc_idx)


def build_class_bytes(iters: int = 100000) -> bytes:
    # Constant pool indices (1-based; Long occupies 2 slots)
    cp = [
        cp_utf8("BenchLoader"),                                # 1
        cp_class(1),                                           # 2
        cp_utf8("java/lang/Object"),                           # 3
        cp_class(3),                                           # 4
        cp_utf8("main"),                                       # 5
        cp_utf8("([Ljava/lang/String;)V"),                     # 6
        cp_utf8("Code"),                                       # 7
        cp_utf8("StackMapTable"),                              # 8
        cp_utf8("java/lang/System"),                           # 9
        cp_class(9),                                           # 10
        cp_utf8("out"),                                        # 11
        cp_utf8("Ljava/io/PrintStream;"),                      # 12
        cp_nat(11, 12),                                        # 13
        cp_fieldref(10, 13),                                   # 14 System.out
        cp_utf8("java/io/PrintStream"),                        # 15
        cp_class(15),                                          # 16
        cp_utf8("println"),                                    # 17
        cp_utf8("(Ljava/lang/String;)V"),                      # 18
        cp_nat(17, 18),                                        # 19
        cp_methodref(16, 19),                                  # 20 PrintStream.println
        cp_utf8("java/lang/StringBuilder"),                    # 21
        cp_class(21),                                          # 22
        cp_utf8("<init>"),                                     # 23
        cp_utf8("()V"),                                        # 24
        cp_nat(23, 24),                                        # 25
        cp_methodref(22, 25),                                  # 26 StringBuilder.<init>
        cp_utf8("loader_ok="),                                 # 27
        cp_string(27),                                         # 28 "loader_ok="
        cp_utf8("append"),                                     # 29
        cp_utf8("(Ljava/lang/String;)Ljava/lang/StringBuilder;"),  # 30
        cp_nat(29, 30),                                        # 31
        cp_methodref(22, 31),                                  # 32 StringBuilder.append(String)
        cp_utf8("(J)Ljava/lang/StringBuilder;"),               # 33
        cp_nat(29, 33),                                        # 34
        cp_methodref(22, 34),                                  # 35 StringBuilder.append(long)
        cp_utf8("toString"),                                   # 36
        cp_utf8("()Ljava/lang/String;"),                       # 37
        cp_nat(36, 37),                                        # 38
        cp_methodref(22, 38),                                  # 39 StringBuilder.toString
        cp_long(1234567),                                      # 40 (and 41)
        None,                                                  # 41 slot occupied by Long
        cp_long(48271),                                        # 42 (and 43)
        None,                                                  # 43 slot occupied by Long
        cp_long(2147483647),                                   # 44 (and 45)
        None,                                                  # 45 slot occupied by Long
        cp_int(iters),                                         # 46 loop limit
    ]

    cp_count = len(cp) + 1
    cp_bytes = b"".join(x for x in cp if x is not None)

    # Build main(String[] args) bytecode
    code = bytearray()
    # ldc2_w #40 (1234567L); lstore_1
    code += b"\x14" + struct.pack(">H", 40) + b"\x40"
    # iconst_0; istore_3
    code += b"\x03\x3e"
    loop_head = len(code)  # offset 6
    # iload_3; ldc #46 (iters); if_icmpge -> loop_exit
    code += b"\x1d\x12\x2e\xa2"
    br_exit_pos = len(code)
    code += b"\x00\x00"  # placeholder
    # lload_1; ldc2_w #42 (48271L); lmul; ldc2_w #44 (2147483647L); lrem; lstore_1
    code += b"\x1f\x14" + struct.pack(">H", 42) + b"\x69\x14" + struct.pack(">H", 44) + b"\x71\x40"
    # iinc 3, 1
    code += b"\x84\x03\x01"
    # goto loop_head
    goto_pos = len(code)
    code += b"\xa7" + struct.pack(">h", loop_head - goto_pos)
    loop_exit = len(code)
    # Patch if_icmpge offset (relative to opcode at br_exit_pos - 1)
    struct.pack_into(">h", code, br_exit_pos, loop_exit - (br_exit_pos - 1))

    # getstatic #14 (System.out)
    code += b"\xb2" + struct.pack(">H", 14)
    # new #22; dup; invokespecial #26
    code += b"\xbb" + struct.pack(">H", 22) + b"\x59\xb7" + struct.pack(">H", 26)
    # ldc #28 ("loader_ok="); invokevirtual #32
    code += b"\x12\x1c\xb6" + struct.pack(">H", 32)
    # lload_1; invokevirtual #35
    code += b"\x1f\xb6" + struct.pack(">H", 35)
    # invokevirtual #39 (toString); invokevirtual #20 (println); return
    code += b"\xb6" + struct.pack(">H", 39) + b"\xb6" + struct.pack(">H", 20) + b"\xb1"

    # StackMapTable: 2 frames
    # Frame 1 at loop_head: append_frame (253 = 251 + 2), offset_delta=loop_head, locals=[ITEM_Long(4), ITEM_Integer(1)]
    # Frame 2 at loop_exit: same_frame at offset_delta = (loop_exit - loop_head - 1)
    delta1 = loop_head
    delta2 = loop_exit - loop_head - 1
    frame1 = struct.pack(">BHB B", 253, delta1, 4, 1)
    if delta2 < 64:
        frame2 = struct.pack(">B", delta2)
    else:
        frame2 = struct.pack(">BH", 251, delta2)
    smt_body = struct.pack(">H", 2) + frame1 + frame2
    smt_attr = struct.pack(">HI", 8, len(smt_body)) + smt_body

    # Code attribute
    max_stack = 6
    max_locals = 4
    code_inner = (
        struct.pack(">HHI", max_stack, max_locals, len(code))
        + bytes(code)
        + struct.pack(">HH", 0, 1)  # 0 exception handlers, 1 attr (StackMapTable)
        + smt_attr
    )
    code_attr = struct.pack(">HI", 7, len(code_inner)) + code_inner

    # main method: public static (0x0009)
    main_method = struct.pack(">HHHH", 0x0009, 5, 6, 1) + code_attr

    out = bytearray()
    out += struct.pack(">IHHH", 0xCAFEBABE, 0, 52, cp_count)
    out += cp_bytes
    out += struct.pack(">HHHH", 0x0021, 2, 4, 0)  # ACC_PUBLIC|ACC_SUPER, this=#2, super=#4, 0 interfaces
    out += struct.pack(">H", 0)  # 0 fields
    out += struct.pack(">H", 1)  # 1 method
    out += main_method
    out += struct.pack(">H", 0)  # 0 class attributes
    return bytes(out)


def main() -> int:
    out_path = sys.argv[1] if len(sys.argv) > 1 else "BenchLoader.class"
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "wb") as fh:
        fh.write(build_class_bytes())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
