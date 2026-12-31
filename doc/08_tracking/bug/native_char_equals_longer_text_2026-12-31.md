# Native: a character equals a longer text that begins with it

- **Id:** native_char_equals_longer_text_2026-12-31
- **Severity:** P2: a comparison gives the wrong answer
- **Status:** open
- **Found:** 2026-12-31, in the review of `text_index_receiver_refused_by_char_code_at_2026-12-31`

```simple
fn main():
    val s = "a7"
    print s[1] == "77"    # true, right: false
    print "77" == s[1]    # true, right: false
    print s[1] != "77"    # false, right: true
    val t = "77"
    print s[1] == t       # true, right: false
    print s[1] == "7"     # true
    print s[1] == ""      # false
```

Measured at 1e4ad6cbb0c with the conversion of #22617's follow-up on top, linux-x86_64: MIR and LLVM IR from the compiler
source, linked against the C runtime. The comparison looks at the first character of the text only. The older lowering
does the same. The interpreter is right.

Until then: `s[1].to_text() == t`.

A repair compares the length of the text too: the text equals the char when it is as long as the char in UTF-8 and has its
code point.
