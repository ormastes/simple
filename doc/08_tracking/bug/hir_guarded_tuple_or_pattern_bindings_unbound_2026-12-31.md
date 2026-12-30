# Guarded or-pattern of tuples: bound names are undefined in MIR

```simple
struct HirType:
    kind: HirTypeKind
enum HirTypeKind:
    Unit
    Bool
    Tuple(elements: [HirType])
fn unify2(t1: HirType, t2: HirType) -> Result<(), text>:
        match (t1.kind, t2.kind):
            case (HirTypeKind.Unit, HirTypeKind.Tuple(elements)) | (HirTypeKind.Tuple(elements), HirTypeKind.Unit) if elements.len() == 0:
                Ok(())
            case _: Err("mismatch")
fn main():
    val e: [HirType] = []
    val u = HirType(kind: HirTypeKind.Unit)
    val t = HirType(kind: HirTypeKind.Tuple(e))
    print "ut={unify2(u, t).is_ok()} tu={unify2(t, u).is_ok()} ub={unify2(u, HirType(kind: HirTypeKind.Bool)).is_ok()}"
```

The file must be inside the checkout.
`simple-runtime native-build --entry <file> --backend llvm -o <out>` fails with
`MIR lowering error: undefined variable elements`.
