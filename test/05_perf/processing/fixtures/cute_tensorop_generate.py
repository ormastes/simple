"""Reproduce the pinned plain and fused CuTe SM121 comparison images."""

from hashlib import file_digest
from importlib import metadata
from pathlib import Path
import sys
from zipfile import ZipFile


def check_installed_wheels(wheelhouse, lock):
    """Use the existing private venv after verifying its installed wheel bytes."""
    for line in lock.read_text().splitlines():
        _, name = line.split()
        package, version, *_ = name.split("-")
        distribution = metadata.distribution(package)
        if distribution.version != version:
            raise RuntimeError(f"{package} requires version {version}")
        with ZipFile(wheelhouse / name) as wheel:
            for item in wheel.infolist():
                if item.is_dir() or item.filename.endswith(".dist-info/RECORD"):
                    continue
                installed = Path(distribution.locate_file(item.filename))
                with installed.open("rb") as local, wheel.open(item) as archive:
                    if file_digest(local, "sha256").digest() != file_digest(archive, "sha256").digest():
                        raise RuntimeError(f"installed wheel content differs at {installed}")


def write_example(example, destination):
    """Drop training-only imports and pass the caller stream explicitly."""
    text = example.read_text()
    for before, after in [
        ("import torch\n", "from cuda.bindings import driver as cuda\n"),
        ("import cutlass.cute.testing as testing\n", ""),
        ("import cutlass.torch as cutlass_torch\n", ""),
        ("        mC: cute.Tensor,\n        epilogue_op:",
         "        mC: cute.Tensor,\n        stream: cuda.CUstream,\n        epilogue_op:"),
        ("            smem=smem_size,", "            smem=smem_size,\n            stream=stream,"),
    ]:
        if text.count(before) != 1:
            raise RuntimeError(f"pinned CuTe example changed at {before!r}")
        text = text.replace(before, after, 1)
    destination.write_text(text[:text.index("\ndef run(")])


def generate(output, fused):
    import cutlass
    import cutlass.cute as cute
    from cutlass.cute.runtime import make_fake_compact_tensor, make_fake_stream
    from tensorop_gemm import TensorOpGemm

    @cutlass.dsl_user_op
    def relu(value, *, loc=None, ip=None):
        return cute.where(value < 0, cutlass.Float32(0), value, loc=loc, ip=ip)

    side = 1024
    ab = cutlass.Float16
    result = cutlass.Float32
    a = make_fake_compact_tensor(ab, (side, side, 1), stride_order=(1, 0, 2), assumed_align=16)
    b = make_fake_compact_tensor(ab, (side, side, 1), stride_order=(0, 1, 2), assumed_align=16)
    d = make_fake_compact_tensor(result, (side, side, 1), stride_order=(1, 0, 2), assumed_align=16)
    gemm = TensorOpGemm(ab, result, result, (2, 2, 1))
    args = (a, b, d, make_fake_stream())
    if fused:
        args += (relu,)
    # Fake tensors and stream produce device code without launching a kernel.
    # Keep the official device images without requesting a host JIT object.
    cute.compile(gemm, *args,
                 options=f"--gpu-arch sm_121a --keep-ptx --keep-cubin --dump-dir {output}")


if __name__ == "__main__":
    action, *arguments = sys.argv[1:]
    if action == "verify":
        check_installed_wheels(*map(Path, arguments))
    elif action == "prepare":
        write_example(*map(Path, arguments))
    elif action == "generate":
        work, output, mode = arguments
        sys.path.insert(0, work)
        generate(Path(output), mode == "relu")
    else:
        raise ValueError(f"unknown CuTe generation action {action}")
