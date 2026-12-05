"""Export the plain companion to the fixed 5x3x1 CuTe ReLU kernel."""
from pathlib import Path
import sys

from cuda.bindings import driver as cuda

import cutlass
import cutlass.cute as cute
from cutlass.cute.runtime import make_fake_compact_tensor, make_fake_stream
from cute_ordered_tile_aot import BLOCK, M, N, strict_product_seeded


@cute.kernel
def row_tile_plain_kernel(a: cute.Tensor, b: cute.Tensor, c: cute.Tensor):
    lane, _, _ = cute.arch.thread_idx()
    if lane < M * N:
        i = lane // N
        j = lane % N
        c[i, j] = strict_product_seeded(a[i].to(cutlass.Float32), b[j].to(cutlass.Float32))


@cute.jit
def row_tile_plain(a: cute.Tensor, b: cute.Tensor, c: cute.Tensor, stream: cuda.CUstream):
    row_tile_plain_kernel(a, b, c).launch(grid=[1, 1, 1], block=[BLOCK, 1, 1], stream=stream)


if __name__ == "__main__":
    out = Path(sys.argv[1])
    a = make_fake_compact_tensor(cutlass.Float16, (M,), assumed_align=2)
    b = make_fake_compact_tensor(cutlass.Float16, (N,), assumed_align=2)
    c = make_fake_compact_tensor(cutlass.Float32, (M, N), stride_order=(1, 0), assumed_align=4)
    compiled = cute.compile(
        row_tile_plain, a, b, c, make_fake_stream(),
        options=f"--gpu-arch sm_121a --keep-ptx --keep-cubin --dump-dir {out} --ptxas-options --fmad=false",
    )
    compiled.export_to_c(file_path=str(out), file_name="simple_cute_plain", function_prefix="simple_cute_plain")
