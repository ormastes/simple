# Native string brace-escape verification

The Linux x86-64 phase 1 compiler at `7cfd4e7b6f11bab19a14992aeab65ff82c878871` compiled and linked a program containing the original issue #18 input. The runtime sources came from the same revision. The compiler SHA-256 was `aebe74742803efdca265b0a79815b14bb1806c37fa48e655a3e8b6f0f544dacf`. [Issue #18](https://github.com/ormastes/simple/issues/18) · [Published phase 1 handoff](https://github.com/ormastes/simple/actions/runs/46263828321/artifacts/15312643098)

```simple
fn main():
    var s = "\n%\{http_code\}"
    val literal = "\t\{literal\}"
    val actual = 71
    print s
    print literal
    print "value={actual}"
```

`native-build` emitted one object and linked it. The executable exited zero. `cmp` matched its stdout against a leading LF, `%{http_code}` followed by LF, a tab followed by `{literal}` and LF, and `value=71` followed by LF.

- Executable SHA-256 `5365b20a9ab6369e9c326c3e6e5f13aa68a5beb3f9898bec0fc83933fd415d49`
- Stdout SHA-256 `a1692e5ec5358998325b46b9bfc7cc427c6d398baef34a6a91102129984c6fba`

The primary-expression and string-interpolation source files match `release/1.0.0` at `fae58fa4831bacd554de8e00fdb8aafc0c5c7034`. This verifies the native reproducer. The interpreter and full SSpec qualification remain pending.
