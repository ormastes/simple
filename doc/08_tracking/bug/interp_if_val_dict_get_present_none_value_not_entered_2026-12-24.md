# Interpreter: if val over get of a dictionary whose value is a present None is not entered

**Status:** OPEN (P2)

val d: {text: u64?} = {"b": None, "c": Some(big)}; if val w = d.get("b"): ... is not entered on the self-hosted interpreter (the key is present, its value is None), while if val w = xs.last() over a [u8?] whose last element is Some is entered and binds the optional. So a present None value and a missing key cannot be told apart through if val. Native gives 0 for the whole case (row native_if_val_over_read_of_optional_elements_gives_zero_2026-12-24). Needs a rule: does if val over d.get bind V (here u64?) when the key is present, as it does for an array of optionals.

## Evidence

2026-12-24: review 131, probe rev131/a.spl case 7: interpreter 101 where 111 was expected, on 95f23a93cb3 and its parent.
