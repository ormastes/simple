"""Emit the entropy bytes, matrix, scale and raster pixels for the IDCT spec."""
from fractions import Fraction
import av

frame = av.VideoFrame(16, 16, "yuv422p10le")
for index, plane in enumerate(frame.planes):
    data = bytearray(plane.buffer_size)
    for y in range(16):
        for x in range(plane.width):
            value = 80 + ((19*x + 29*y + 11*x*y + 227*(x % 3 == 1)) % 840) if index == 0 else 512
            at = y * plane.line_size + x * 2
            data[at:at + 2] = value.to_bytes(2, "little")
    plane.update(data)
encoder = av.CodecContext.create("prores_ks", "w")
encoder.width, encoder.height = 16, 16
encoder.time_base, encoder.pix_fmt = Fraction(1, 24), "yuv422p10le"
encoder.options = {"profile": "standard"}
packet, = encoder.encode(frame) + encoder.encode(None)
raw = bytes(packet)
picture = 8 + int.from_bytes(raw[8:10], "big")
picture_header = raw[picture] >> 3
slices = int.from_bytes(raw[picture + 5:picture + 7], "big")
assert slices == 1 and raw[27] & 2
slice_start = picture + picture_header + 2 * slices
plane_start = slice_start + (raw[slice_start] >> 3)
size = int.from_bytes(raw[slice_start + 2:slice_start + 4], "big")
parsed, = av.CodecContext.create("prores", "r").decode(packet)
reference = parsed.planes[0]
pixels = bytes(reference)
print("qscale",raw[slice_start + 1])
print("matrix",list(raw[28:92]))
print("entropy",list(raw[plane_start:plane_start + size]))
for y in range(16):
    print("row", [int.from_bytes(pixels[y*reference.line_size+2*x:y*reference.line_size+2*x+2],"little") for x in range(16)])
