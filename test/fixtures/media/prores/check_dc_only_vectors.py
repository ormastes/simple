"""Regenerate expected 8x8 luma values with PyAV and FFmpeg's ProRes decoder.

The fixture is one independently encoded prores_ks standard-profile packet:
128x96 yuv422p10le, Y=384 and U=V=512. Only its first slice is modified.
"""
from pathlib import Path

import av


def reconstruct(dc, qscale_code, dc_weight):
    packet = bytearray(Path(__file__).with_name("dc_only_422.frame").read_bytes())
    assert packet[176:182] == bytes.fromhex("30 04 00 06 00 03")
    packet[28] = dc_weight
    packet[177] = qscale_code
    unsigned_dc = 2 * dc if dc >= 0 else -2 * dc - 1
    if unsigned_dc < 32:
        prefix = "1" + format(unsigned_dc, "05b")
    else:
        value = unsigned_dc + 32
        prefix = "0" * (value.bit_length() - 6) + format(value, "b")
    bits = prefix + "1000" + "1" * 30
    assert len(bits) <= 48
    packet[182:188] = int(bits.ljust(48, "0"), 2).to_bytes(6, "big")
    frame, = av.CodecContext.create("prores", "r").decode(av.Packet(bytes(packet)))
    plane = frame.planes[0]
    raw = bytes(plane)
    pixels = set()
    for y in range(8):
        for x in range(8):
            offset = y * plane.line_size + 2 * x
            pixels.add(int.from_bytes(raw[offset:offset + 2], "little"))
    sample, = pixels
    return sample


if __name__ == "__main__":
    for dc, scale, weight, expected in [
        (-256, 4, 4, 384), (1, 1, 15, 513), (-15, 1, 31, 498),
        (1, 129, 4, 529), (-256, 10, 10, 4), (255, 10, 10, 1019),
    ]:
        assert reconstruct(dc, scale, weight) == expected
    print("6 independent 8x8 luma blocks matched FFmpeg")
