# xs.find(..) over an array of optionals is refused on both lanes

**Status:** verification_pending (P3)

val ys: [i64?] = [None, Some(1)]; if val w = ys.find(\e: true): ... The interpreter answers 'unresolved method call: find (receiver kind array)'; native code answers 'mir: unsupported in stage2: array.find() over a non-primitive element type (only integer, float, bool and text elements are lowered); write the loop'. Both are loud. The ruling on decision 38, second point, names find among the eight built-in reads that return the flat T?, so once it exists for such an array a None element and no element must be the same answer.

## Evidence

2026-12-24: probe ~/.cache/c21f/values4-keep/ifvalnone/o2.spl on release 7b46d6b671e, both lanes. The file named is not a located cause.
