# A13 strict FP64 dot product

Diagnostic compiler SHA-256 ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd, smoke 47627857821, source 676eb35feeaf2c7c35576942681accd2d67ea7b5. The normal LLVM native build used the two fixture sources from this commit, the matched runtime pair and the canonical C runtime cache shown in source-runtime.json. Both archive leaves were opened. args.json and inputs.json record the final linker invocation and captured private input identities; archived runtime opening alone does not prove final binding. The dot definition lives in input 22-aot-cb039d…o.

Simple application 74,592 bytes, SHA-256 1db0a856c282616f13e8ad38fec0a5cce39f64523597207ff132e26c614b8f8d. C 16,112 bytes, 051d2b1520693b834456c39cbd54d4d566753c2e4c74c2a51812505db8beb2dd. Rust 4,493,056 bytes, cdb674cfc6ac7d7df3485055263a2211549a4416ee5cc5a3b1663ec8c54e5b4d. Comparative kernel harness 4,460,712 bytes, bf2bf2a380285f4158d7676a93d932c70d7d97d45b71a59060f61b9c094d82c8.

The 39 CLI observations in correctness.json cover eight valid lengths through 524288 and five invalid argv combinations on each lane. The independent integer numerator oracle accumulates (i mod 31 - 15) × (7i mod 29 - 14); the exact printed answer is the FP result scaled by 128. The C task uses -O3 -ffp-contract=off -fno-fast-math, Rust uses opt-level=3 without fast math. The Simple sources are the ordinary workload bench.spl and app/compiler_perf/matched_dot_f64.spl.

The kernel controller linked the captured final Simple dot object and canonical C runtime objects. Six untimed runs at lengths 0,1,17,257,4096,65536 compared every generated input bit and the result against the independent oracle. timing.c includes explicit cancellation and multiply-add contraction counterexamples plus empty/unequal length controls. bits.txt records aggregate success and source object identity; the untimed kernel runs produced no per-element log. See verify.py for the collection protocol. The retained producer did not pass full bootstrap admission.

CPU 49, one untimed warmup then seven rotating-order measurements per language and size. Task measures fresh direct process through exit, including input creation and output. Kernel times strict dot over prepared arrays; complete input validation falls outside the kernel clock. Median milliseconds follow.

| Boundary | Elements | Simple | C | Rust |
|---|---:|---:|---:|---:|
| task | 4096 | 3.1567 | 2.4399 | 2.7413 |
| task | 65536 | 11.8579 | 2.3739 | 3.6592 |
| task | 524288 | 80.5482 | 10.5401 | 10.7606 |
| kernel | 4096 | 0.1089 | 0.0045 | 0.0044 |
| kernel | 65536 | 2.0402 | 0.0760 | 0.0936 |
| kernel | 524288 | 16.0543 | 0.9538 | 0.7431 |
