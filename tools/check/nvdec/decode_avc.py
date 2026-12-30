"""Verify visible AVC samples using FFmpeg's CUDA hardware decoder on one fixture."""
import argparse
import hashlib
import io
from pathlib import Path

import av


def encode_control(source, width, height):
    with av.open(str(source), format="mpegts") as stream:
        frame = next(stream.decode(video=0)).reformat(width, height, "yuv420p")
    frame.pts = None
    data = io.BytesIO()
    with av.open(data, mode="w", format="mpegts") as container:
        output = container.add_stream("libx264", rate=25)
        output.codec_context.width = width
        output.codec_context.height = height
        output.codec_context.pix_fmt = "yuv420p"
        for packet in output.encode(frame) + output.encode(None):
            container.mux(packet)
    return data.getvalue()


def decode(data, accelerator):
    with av.open(io.BytesIO(data), format="mpegts", hwaccel=accelerator) as container:
        stream = container.streams.video[0]
        frames = list(container.decode(stream))
        if len(frames) != 1:
            raise ValueError("expected one decoded frame")
        frame = frames[0].reformat(format="yuv420p")
        visible = bytearray()
        for plane in frame.planes:
            raw = bytes(plane)
            for row in range(plane.height):
                start = row * plane.line_size
                visible.extend(raw[start:start + plane.width])
        return frame.width, frame.height, stream.codec_context.is_hwaccel, visible


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("width", type=int)
    parser.add_argument("height", type=int)
    args = parser.parse_args()
    data = encode_control(args.source, args.width, args.height)
    reference = decode(data, None)
    accelerator = av.codec.hwaccel.HWAccel("cuda", allow_software_fallback=False)
    actual = decode(data, accelerator)
    if actual[:3] != (args.width, args.height, True) or reference[2] or reference[3] != actual[3]:
        raise RuntimeError("hardware route, frame dimensions or sample parity failed")
    print(args.source.name, actual[:3], len(actual[3]), hashlib.sha256(actual[3]).hexdigest())
