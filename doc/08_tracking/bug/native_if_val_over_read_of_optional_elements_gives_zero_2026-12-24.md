# Native: if val over last / first of a [u8?] and over get of a {text: u64?} gives 0

**Status:** OPEN (P1)

val xs: [u8?] = [None, Some(250u8)]; if val w = xs.last(): out = (w ?? 1u8) as i64; if val f = xs.first(): out = out * 10 + ((f ?? 1u8) as i64) gives 2501 on the self-hosted interpreter and 0 natively. val d: {text: u64?} = {"b": None, "c": Some(big)}; the two if val over d.get give 101 on the interpreter and 0 natively. Related rows: native_optional_element_other_reads_tagged_2026-12-23 (first, last, get, pop read eight times a bare optional element, verification pending) and native_dict_get_optional_value_reads_tagged_2026-12-23 (in progress) describe ?? over these reads for i64?; this is the if val binder with narrow and u64 payloads, measured on release source e96b2f6a786. Silent.

## Evidence

2026-12-24: review 131, probe ~/.cache/c21f/values4-keep/rev131/a.spl cases 6 and 7, same on 95f23a93cb3 and its parent. Not run: Cranelift, self-hosted binary, optimised levels; not checked whether the two related repairs change it.
