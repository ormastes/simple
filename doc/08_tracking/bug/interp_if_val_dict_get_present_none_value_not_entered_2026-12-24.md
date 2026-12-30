# Interpreter: a built-in read of a container of optionals (last, first, pop, get(i), d.get) answers Some(None) for a None element; decided: the flat option, as native

**Status:** CLOSED (P2; 2026-12-25 — verified all 5 reads flatten via `interp_read_option`/`interp_read_accessor`, `interpreter_if_val_present_none_spec.spl` 10/10 PASS including native parity + `interpreter_if_val_present_none_prevention_spec.spl` 1/1 PASS)

Written anew 2026-12-24 after the ruling on decision 38, second point (review 150). The id is kept; it says 'not entered', the defect is that the interpreter DOES enter. Rule: the eight built-in reads of a container of optionals return the flat T?: last(), first(), pop(), get(i), d.get(k), find(..), min(), max(). A None element and 'no element' are the same answer. Native code does this today. The self-hosted interpreter wraps the element once more, Some(None) and Some(Some(x)), in last, first, pop, get(i) and d.get(k). What follows for a present None element: if val w = xs.last() is entered (decided: not); match with Some(_), if val Some(w) and is_some() count it as present (review 150: interpreter 0 1 1 for absent, None element, Some(5); native 0 0 1); for a present Some(x) element the bound w is still an option, so w + 1 stops with 'invalid operands for +', and xs.last() ?? 9 stops the same way. The binders, ??, match, is_some and is_none are NOT the defect and do not change: they look at the outer level only. A user function, a field, a generic container (Q<i64?> with take() -> T?) and every next(), built-in or written, keep Some(None) as a present value on every lane; while val w = q.take() takes every element. The repair is in the five reads of the interpreter. find is refused on both lanes (row array_find_over_optional_elements_refused_2026-12-24); min and max over optionals were not measured.

## Evidence

2026-12-24: probe ~/.cache/c21f/values4-keep/d38/n.spl on release 1f67dfd6112, eight cases ({text: u64?} get of a present None, a missing key, a present Some; the same for {text: i64?}; [Some(1), None].last(); [None, Some(1)].last()): decided 0 0 1 0 0 1 0 1, interpreter 1 0 1 1 0 1 1 1, native 0 0 1 0 0 1 0 1.

2026-12-24: release 7b46d6b671e, one function for each of last, first, pop, get(i), d.get (fixture test/fixtures/compiler/if_val_present_none/accessors.spl of the repair branch): the interpreter stops with 'invalid operands for +' in each, because the bound element of a present Some is still an option; xs.last() ?? 9 gives '1 1 nil' for '7 7 9'. Native code is right in all of them.

2026-12-24: review 150 (review150.md), not rerun here: match xs.last() / if val Some(w) / is_none() give 0 1 1 on the interpreter and 0 0 1 natively; a first repair in the binders (6a35e6354c4) made a user's Q<i64?> drained with while val take() stop at the first None and was not taken.

The file named is where the five reads are built in the interpreter.
