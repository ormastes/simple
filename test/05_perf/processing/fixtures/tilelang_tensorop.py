"""Generate the pinned SM121 compare-only TileLang kernels without device execution."""

from pathlib import Path
import sys
from tilelang import language as T
from tilelang.tools.compile_only import compile_kernel_source


def gemm(bm, bn, relu, side=None):
    rows, cols, inner = (side, side, side) if side else (
        T.dynamic("rows"), T.dynamic("cols"), T.dynamic("inner"))
    bk = 32

    @T.prim_func
    def gemm_tile(left: T.Tensor((rows, inner), "float16"),
                  right: T.Tensor((inner, cols), "float16"),
                  output: T.Tensor((rows, cols), "float32")):
        with T.Kernel(T.ceildiv(cols, bn), T.ceildiv(rows, bm), threads=128) as (bx, by):
            a = T.alloc_shared((bm, bk), "float16")
            b = T.alloc_shared((bk, bn), "float16")
            c = T.alloc_fragment((bm, bn), "float32")
            T.clear(c)
            for k in T.Pipelined(T.ceildiv(inner, bk), num_stages=3):
                if side:
                    T.copy(left[by * bm, k * bk], a, disable_tma=True)
                    T.copy(right[k * bk, bx * bn], b, disable_tma=True)
                else:
                    for i, j in T.Parallel(bm, bk):
                        a[i, j] = T.if_then_else((by * bm + i < rows) and (k * bk + j < inner), left[by * bm + i, k * bk + j], T.float16(0))
                    for i, j in T.Parallel(bk, bn):
                        b[i, j] = T.if_then_else((k * bk + i < inner) and (bx * bn + j < cols), right[k * bk + i, bx * bn + j], T.float16(0))
                T.gemm(a, b, c)
            for i, j in T.Parallel(bm, bn):
                if (by * bm + i < rows) and (bx * bn + j < cols):
                    val = c[i, j]
                    if relu:
                        val = T.if_then_else(val < T.float32(0), T.float32(0), val)
                    output[by * bm + i, bx * bn + j] = val
    return gemm_tile


out = Path(sys.argv[1])
for side in (0, 128, 256, 512, 1024):
    for mode in ("plain", "relu"):
        source = compile_kernel_source(gemm(32, 64, mode == "relu", side),
                                       target={"kind": "cuda", "arch": "sm_121"})
        # Source paths do not affect the program. Drop absolute path line markers
        # so independent offline output directories produce the same sources.
        name = f"tilelang_tensorop_{side}_{mode}"
        source = "\n".join(line for line in source.splitlines() if not line.startswith("#line "))
        (out / (name + ".cu")).write_text(source + "\n")
