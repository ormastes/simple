from pathlib import Path
import sys

from cuda.bindings import driver as cuda

import cutlass
import cutlass.cute as cute
from cutlass.cute.runtime import make_fake_compact_tensor, make_fake_stream
from cutlass.cutlass_dsl import T, dsl_user_op
from cutlass._mlir.dialects import llvm

M = 5
N = 3
BLOCK = 128

@dsl_user_op
def strict_product_seeded(left: cutlass.Float32, right: cutlass.Float32, *, loc=None, ip=None):
    return cutlass.Float32(llvm.inline_asm(T.f32(), [left.ir_value(loc=loc, ip=ip), right.ir_value(loc=loc, ip=ip)],
        "mul.rn.f32 $0, $1, $2; add.rn.f32 $0, $0, 0f00000000;", "=f,f,f",
        is_align_stack=False, asm_dialect=llvm.AsmDialect.AD_ATT, loc=loc, ip=ip))

@cute.kernel
def row_tile_kernel(a: cute.Tensor, b: cute.Tensor, c: cute.Tensor):
    lane, _, _ = cute.arch.thread_idx()
    if lane < M * N:
        i = lane // N
        j = lane % N
        value = strict_product_seeded(a[i].to(cutlass.Float32), b[j].to(cutlass.Float32))
        if value < cutlass.Float32(0.0):
            value = cutlass.Float32(0.0)
        c[i,j] = value

@cute.jit
def row_tile(a: cute.Tensor, b: cute.Tensor, c: cute.Tensor, stream: cuda.CUstream):
    row_tile_kernel(a, b, c).launch(grid=[1, 1, 1], block=[BLOCK, 1, 1], stream=stream)

if __name__ == "__main__":
    out = Path(sys.argv[1])
    a = make_fake_compact_tensor(cutlass.Float16, (M,), assumed_align=2)
    b = make_fake_compact_tensor(cutlass.Float16, (N,), assumed_align=2)
    c = make_fake_compact_tensor(cutlass.Float32, (M, N), stride_order=(1, 0), assumed_align=4)
    fn = cute.compile(row_tile, a, b, c, make_fake_stream(),
        options=f"--gpu-arch sm_121a --keep-ptx --keep-cubin --dump-dir {out} --ptxas-options --fmad=false")
    fn.export_to_c(file_path=str(out), file_name="simple_cute_tile", function_prefix="simple_cute_tile")
    print("exported CuTe AOT",cutlass.__version__,out,flush=True)
