# Native long-text search and UTF-8 indexing verification

The Linux x86-64 phase 1 compiler from source `7cfd4e7b6f11bab19a14992aeab65ff82c878871` built both probes against matching runtime sources. The compiler SHA-256 was `aebe74742803efdca265b0a79815b14bb1806c37fa48e655a3e8b6f0f544dacf`. Both executables exited zero and their stdout matched the expected bytes. [Published phase 1 handoff](https://github.com/ormastes/simple/actions/runs/46263828321/artifacts/15312643098)

## Long-text search

The first probe constructed a 12,404-character string at runtime. `contains("id")` returned `false` for that string and `true` when the needle was added at either end. [Issue #15](https://github.com/ormastes/simple/issues/15)

```simple
fn main():
    var body = "header"
    var n = 0
    while n < 12398:
        body = body + "x"
        n = n + 1
    print body.len()
    print body.contains("id")
    print (body + "id").contains("id")
    print ("id" + body).contains("id")
    val unicode = "Aé雪Z"
    print unicode.len()
    print unicode[unicode.len() - 1]
```

Executable SHA-256 `21a7382e4784747f909ceccd9d43ae746bbd38b35884a5f372b76be328eb2bc6`.

## Backward UTF-8 traversal

The first probe measured `Aé雪Z` as four characters. The second probe started at `len() - 1` and printed `Z`, `雪`, `é`, and `A` on successive lines. [Issue #16](https://github.com/ormastes/simple/issues/16)

```simple
fn main():
    val value = "Aé雪Z"
    var index = value.len() - 1
    while index >= 0:
        print value[index]
        index = index - 1
```

Executable SHA-256 `83a07651aeed11b35c17340fc2cdc6a41f46d92452e44e2e74ef2e100c90722a`.

These checks cover the native text operations. The historical SPipe and interpreter paths remain pending verification with a matching full CLI.
