set pagination off
set confirm off
set debuginfod enabled off
set breakpoint pending on
set print thread-events off
python
import hashlib
import os
from collections import Counter, defaultdict
import gdb

image = os.path.realpath(os.environ["SIMPLE_TILE_PERF_WITNESS_IMAGE"])
profile = os.environ["SIMPLE_TILE_PERF_WITNESS_PROFILE"]
relu = os.environ.get("SIMPLE_TILE_PERF_WITNESS_RELU", "false") == "true"
candidate128 = profile == "gb10-candidate-ordered-ragged-128-256-512-1024-fused-stage2"
candidate256 = candidate128 or profile == "gb10-candidate-ordered-ragged-256-512-1024-fused-stage2"
combined = candidate256 or profile == "gb10-candidate-ordered-ragged-512-1024-fused-stage2"
cutlass_relu = combined or profile == "gb10-candidate-512-tma-relu-1024-cutlass-relu-stage2"
ordered = combined or profile == "gb10-candidate-ordered-ragged-512-tma-relu-1024-cutlass-stage2"
fused_profile = ordered or cutlass_relu or profile == "gb10-candidate-512-tma-relu-1024-cutlass-stage2"
assert not relu or fused_profile
shapes = {(33, 47, 29), (128, 128, 128), (256, 256, 256),
          (512, 512, 512), (257, 769, 511), (1024, 1024, 1024)}
allowed_shapes = shapes | {(5, 3, 1)}
tuned = {(257, 769, 511)}
stage2 = fused_profile or profile == "gb10-candidate-512-tma-1024-cutlass-stage2"
tma = stage2 or profile == "gb10-candidate-512-tma-1024-cutlass"
experimental = tma or profile == "gb10-candidate-1024-cutlass"
native_shape = (1024, 1024, 1024)
tma_shape = (512, 512, 512)
native_routes = {native_shape: ("cutlassTensorOp64x128x32Stage2" if stage2 else "cutlassTensorOp64x128x32", (16, 8, 1, 128, 1, 1, 24576 if stage2 else 36864))} if experimental and not relu else {}
if cutlass_relu and relu:
    native_routes[native_shape] = ("cutlassTensorOp64x128x32ReluStage2", (16, 8, 1, 128, 1, 1, 24576))
if tma:
    native_routes[tma_shape] = ("nativeTma512SixColumnRelu" if relu else "nativeTma512SixColumn", (48, 1, 1, 128, 1, 1, 0))
fused128_shape = (128, 128, 128)
if candidate128 and relu:
    native_routes[fused128_shape] = ("nativeTensorOp128OrderedRelu", (32, 1, 1, 128, 1, 1, 0))
fused256_shape = (256, 256, 256)
if candidate256 and relu:
    native_routes[fused256_shape] = ("nativeTensorOp256Relu", (32, 1, 1, 128, 1, 1, 0))
ragged_shape = (33, 47, 29)
if ordered:
    native_routes[ragged_shape] = ("nativeOrderedRaggedRelu" if relu else "nativeOrderedRagged", (33, 1, 1, 64, 1, 1, 0))
assert experimental or profile in {"gb10-odd-plain-lt", "gb10-odd-256-plain-lt", "gb10-measured-plain-lt"}
if profile != "gb10-odd-plain-lt":
    tuned.add((256, 256, 256))
if experimental or profile == "gb10-measured-plain-lt":
    tuned.add((128, 128, 128))
counts = defaultdict(Counter)
inspected = set()
active = None
errors = []
exits = []
native_handles = {}
submission_spans = None
next_map = 0


def from_child(frame):
    if frame is None:
        return False
    path = gdb.solib_name(frame.pc())
    return bool(path) and os.path.realpath(path) == image


class NativeBound(gdb.FinishBreakpoint):
    def __init__(self, frame, output, shape):
        super().__init__(frame, internal=True)
        self.output = output
        self.shape = shape

    def stop(self):
        try:
            assert (int(gdb.parse_and_eval("$x0")) & 0xFFFFFFFF) == 0
            data = bytes(gdb.selected_inferior().read_memory(self.output, 8))
            handle = int.from_bytes(data, "little")
            assert handle and self.shape not in native_handles
            native_handles[self.shape] = handle
        except (AssertionError, gdb.error, TypeError, ValueError) as error:
            errors.append(str(error) or "native_bind_return")
        return False


class Observe(gdb.Breakpoint):
    def __init__(self, symbol, event, vendor=False):
        super().__init__(symbol, internal=True)
        self.event = event
        self.vendor = vendor

    def stop(self):
        global active, submission_spans, next_map
        frame = gdb.newest_frame()
        if not from_child(frame.older() if self.vendor else frame):
            return False
        try:
            if self.event == "inspect":
                assert active is None
                descriptor = int(gdb.parse_and_eval("$x0"))
                data = bytes(gdb.selected_inferior().read_memory(descriptor, 24))
                fields = [int.from_bytes(data[i:i + 4], "little") for i in range(0, 24, 4)]
                shape = tuple(fields[2:5])
                assert fields[:2] == [72, 1] and fields[5] == 0
                assert shape in allowed_shapes and shape not in counts and shape not in inspected
                inspected.add(shape)
                return False
            if self.event == "prepare":
                assert active is None
                request = int(gdb.parse_and_eval("$x0"))
                data = bytes(gdb.selected_inferior().read_memory(request, 24))
                fields = [int.from_bytes(data[i:i + 4], "little") for i in range(0, 24, 4)]
                assert fields[:2] == [40, 1] and fields[5] == (2 if relu else 1)
                active = tuple(fields[2:5])
                assert active in inspected and active not in counts
            assert active is not None
            event = self.event
            if event == "native_bind":
                assert active in native_routes
                output = int(gdb.parse_and_eval("$x0"))
                entry = gdb.parse_and_eval("(const char *) $x2").string()
                if active == tma_shape:
                    assert entry == "gb10_f16_512_tma_six_column_tiles" + ("_relu" if relu else "")
                elif candidate128 and relu and active == fused128_shape:
                    assert entry == "simple_f16_128_ordered_relu_16x32"
                elif candidate256 and relu and active == fused256_shape:
                    assert entry == "simple_f16_256_triple32x64_relu"
                elif ordered and active == ragged_shape:
                    assert entry == "processing_exact_33x47x29_ordered" + ("_relu" if relu else "") + "_f16_f32"
                else:
                    assert entry.startswith("_ZN7cutlass6Kernel")
                    assert "GemmShapeILi64ELi128ELi32E" in entry
                    if cutlass_relu and relu:
                        assert hashlib.sha256(entry.encode("ascii")).hexdigest() == "f4b7be7f4658b3028d5e3f6909baf558ef04589dccb15731d150a2840e889184"
                    elif stage2:
                        assert hashlib.sha256(entry.encode("ascii")).hexdigest() == "902f19522540c274636e15a0f6e9bff6cdad2539ad4541ccf2b78161a7bbafaa"
                NativeBound(frame, output, active)
            if event == "submit" and active == tma_shape and tma:
                assert submission_spans is None
                address = int(gdb.parse_and_eval("$x0"))
                data = bytes(gdb.selected_inferior().read_memory(address + 24, 24))
                submission_spans = tuple(int.from_bytes(data[i:i + 8], "little") for i in (0, 8, 16))
                assert all(span and span % 256 == 0 for span in submission_spans)
                next_map = 0
            if event == "tensor_map":
                assert tma and active == tma_shape and submission_spans is not None
                assert next_map < 4
                assert int(gdb.parse_and_eval("$x3")) == submission_spans[int(next_map != 0)]
                box = int(gdb.parse_and_eval("$x6"))
                data = bytes(gdb.selected_inferior().read_memory(box, 8))
                assert (int.from_bytes(data[:4], "little"), int.from_bytes(data[4:], "little")) == ((64, 64, 16, 32)[next_map], 64)
                next_map += 1
            if event == "native_issue":
                assert active in native_routes
                event, expected_geometry = native_routes[active]
                handle = int(gdb.parse_and_eval("$x0"))
                geometry = tuple(int(gdb.parse_and_eval(f"$x{i}")) & 0xFFFFFFFF for i in range(1, 8))
                assert native_handles.get(active) == handle and geometry == expected_geometry
                if active == tma_shape:
                    assert submission_spans is not None and next_map == 4
                    submission_spans = None
            counts[active][event] += 1
            if self.event == "retire":
                active = None
        except (AssertionError, gdb.error, TypeError, ValueError) as error:
            errors.append(str(error) or self.event)
        return False


def exited(event):
    exits.append(getattr(event, "exit_code", None))


gdb.events.exited.connect(exited)
probes = [
    Observe("rt_tile_aot_gemm_relu_inspect_v1" if relu else "rt_tile_aot_gemm_inspect_v1", "inspect"),
    Observe("rt_tile_aot_executor_prepare_v1", "prepare"),
    Observe("rt_tile_aot_executor_begin_capture_v1", "begin_capture"),
    Observe("rt_tile_aot_gemm_relu_submit_v1" if relu else "rt_tile_aot_gemm_submit_v1", "submit"),
    Observe("rt_tile_aot_executor_retire_v1", "retire"),
    Observe("cublasLtMatmul", "cublasLtMatmul", vendor=True),
    Observe("cublasGemmEx", "cublasGemmEx", vendor=True),
]
if experimental:
    probes += [
        Observe("cuModuleGetFunction", "native_bind", vendor=True),
        Observe("cuLaunchKernel", "native_issue", vendor=True),
    ]
if tma:
    probes.append(Observe("cuTensorMapEncodeTiled", "tensor_map", vendor=True))
gdb.execute("run")
if (exits != [0] or errors or active is not None or submission_spans is not None
        or not shapes <= counts.keys() or inspected != counts.keys()):
    raise RuntimeError(f"prepared CUDA witness {exits=} {active=} {errors=} {inspected=} {counts=}")
for shape, events in sorted(counts.items()):
    route = "cublasLtMatmul" if relu or shape in tuned else "cublasGemmEx"
    if shape in native_routes:
        route = native_routes[shape][0]
    expected = {"prepare": 1, "begin_capture": 1, "submit": 2, "retire": 1, route: 2}
    if shape in native_routes:
        expected["native_bind"] = 1
    if tma and shape == tma_shape:
        expected["tensor_map"] = 8
    if events != expected:
        raise RuntimeError(f"wrong prepared CUDA vendor route for {shape}: {events}")
    print(f"# simple_cublas_vendor shape={shape[0]}x{shape[1]}x{shape[2]} entry={route}")
print("PASS exact prepared CUDA artifact dispatch and lifecycle")
end
