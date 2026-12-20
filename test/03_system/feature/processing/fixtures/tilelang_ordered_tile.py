"""Compile a dynamic portable Tile GEMM+ReLU contract without running a GPU."""
from pathlib import Path
import argparse

from tilelang import language as T
from tilelang.tools.compile_only import compile_kernel_source


def make_ordered_tile(relu: bool):
    rows = T.dynamic("rows")
    cols = T.dynamic("cols")
    inner = T.dynamic("inner")
    @T.prim_func
    def ordered_tile(
        left: T.Tensor((rows, inner), "float16"),
        right: T.Tensor((inner, cols), "float16"),
        output: T.Tensor((rows, cols), "float32"),
    ):
        with T.Kernel(T.ceildiv(rows * cols, 32), threads=32) as block:
            acc = T.alloc_local((1,), "float32")
            for lane in T.Parallel(32):
                linear = block * 32 + lane
                if linear < rows * cols:
                    row = linear // cols
                    col = linear % cols
                    acc[0] = T.float32(0)
                    for k in T.serial(inner):
                        acc[0] = acc[0] + T.cast(left[row, k], "float32") * T.cast(right[k, col], "float32")
                    if relu:
                        output[row, col] = T.if_then_else(acc[0] < T.float32(0), T.float32(0), acc[0])
                    else:
                        output[row, col] = acc[0]

    return ordered_tile


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    options = parser.parse_args()
    generated = compile_kernel_source(
        make_ordered_tile(relu=True),
        target={"kind": "cuda", "arch": "sm_121"},
    )
    options.output.write_text(generated)
