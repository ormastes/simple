# Interpreter: a push made inside a nested fn is not seen by the caller, native shows it

**Status:** FIXED (P2, 2026-12-27, wave4b-hir-interp)

pub fn locals: fn put(xs: [i64], v: i64) -> i64: xs.push(v); xs.len() as a nested fn; var ys = [1]; val r = put(ys, 5); r * 10 + ys.len() gives 21 on the self-hosted interpreter and 22 in native code, for the positional and the named call alike. Which lane is right depends on the rule for a non-mut array parameter of a nested fn; the two lanes must agree. Older than the named-argument work.

## Evidence

2026-12-24: measured on edba7dd1c34 and 76d29bda167 with ~/.cache/c21f/values4-keep/argorder/nlocal.spl: interpreter 21 21, native 22 21 before and 22 22 after 76d29bda167. Reviews 125 and 129.
