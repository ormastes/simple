# Strict source JIT qualification

- [ ] Run the Cranelift strict native entry SSpec on a self-hosted composition with the static Cranelift lane installed. Preserve the binary identity, exit status and provider receipt.
- [ ] Run the same scalar source on a composition without Cranelift. Verify refusal before entry and absence of an execution receipt.
- [ ] Measure cold and warm one-shot execution against the same source in interpreter mode after both correctness controls pass.
