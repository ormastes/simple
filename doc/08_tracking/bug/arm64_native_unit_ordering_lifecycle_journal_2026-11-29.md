# ARM64 native unit ordering in the container lifecycle journal

The admitted Phase 2 compiler reported an unresolved operator overload for
`ContainerJournalGenerationV1` while lowering the Caret Suite closure.
The journal generation is an integer-backed unit. Comparing two values with
`<` reaches ordinary struct operator lookup on the affected producer.

A focused native executable imported the production journal encoder and
decoder. On source `9daeb15d0b1`, the same compiler failed during MIR lowering
with exit 1. Its SHA-256 was
`c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0`.

The journal now compares the integer projection to zero at both validation
sites. The public types and SDN field stay the same. The updated eight-module
LLVM build linked and ran on Linux ARM64 with exit 0. A negative generation
was refused by the encoder and strict decoder. Zero was accepted and a
positive generation round-tripped.

The compiler behavior can be investigated through the original
`journal.generation < ContainerJournalGenerationV1(0)` comparison. The
journal's native fixture verifies the local workaround. Full Caret Suite
qualification still requires a completed product build.
