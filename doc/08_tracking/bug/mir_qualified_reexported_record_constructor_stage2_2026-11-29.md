# Stage 2 native lowering of a record constructor through a module alias

**Status** Open

The admitted ARM64 Stage 2 compiler fails to lower a qualified constructor
through the Tile module alias. The Tile module imports the record and includes
it in its export list. The same alias resolves the Tile module’s ordinary
exported functions.

```simple
use std.gc_async_mut.gpu.tile as gpu

fn region():
    gpu.ProcessingTileOutputRegion(row: 0, col: 0, rows: 1, cols: 1)
```

The retained LLVM entry-closure run rejected the constructor at MIR lowering
with `undefined variable gpu` and `unresolved method call 'ProcessingTileOutputRegion'`.
Diagnostics are in `/tmp/simple-tile-configured-source-proof.Xa6h2q/build.log`
for the exact source commit `87730514786`. The source imports the nominal
constructor from `std.common.processing.tile_ir` while keeping the module
alias for ordinary GEMM calls.

Compare this form with a module that uses an explicit `export use` for the
nominal. A regression should assert that a supported qualified constructor
resolves to the same nominal as the direct import in interpreted and native
execution.
