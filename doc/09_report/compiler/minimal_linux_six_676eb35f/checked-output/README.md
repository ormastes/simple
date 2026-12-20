# Why checked Hello retains more code

The Linux checked Hello leaf linked to 84,392 bytes. A component calling the same checked descriptor writer directly with the literal's address and byte count linked to 49,872 bytes, saving 34,520 bytes. Both wrote the same 12 bytes and returned 1 when stdout pointed to /dev/full. The writer itself occupied 134 bytes in both executables.

| ELF bytes | Ordinary checked | Checked leaf | Default print | Checked ABI component |
|---|---:|---:|---:|---:|
| File | 84,752 | 84,392 | 49,888 | 49,872 |
| Executable instructions (.text) | 25,488 | 25,488 | 4,736 | 4,800 |
| Unwind records (.eh_frame) | 3,248 | 3,248 | 844 | 916 |
| Static symbol table (.symtab) | 18,864 | 18,696 | 14,328 | 14,280 |
| Symbol names (.strtab) | 11,695 | 11,504 | 7,619 | 7,603 |
| Zero-initialized virtual storage (.bss) | 533,505 | 533,505 | 49,467 | 49,467 |
| Zero-initialized thread storage (.tbss) | 4,416 | 4,416 | 40 | 40 |

The checked programs' emitted main functions both call the literal-string constructor, string accessors, byte-array constructor and the same descriptor-write wrapper. That wrapper accepts arbitrary byte arrays. Its packing path calls the fallible byte-buffer allocator and handles its result. The emitted allocator and enum machinery brings in 360,448 bytes of guard slots, a 98,304-byte enum table and a 16,384-byte enum index. These are virtual reservations. The sections occupy no data bytes on disk, and this experiment measured no resident memory.

The direct component replaced the compiled Simple application objects with a small C entry in the captured mold command. The entry shim and all 53 supplemental C runtime objects matched the original checked leaf's SHA-256 values. The C entry returns the boolean result of the existing descriptor writer as an application exit status. Independent variants exercised embedded NUL and non-ASCII bytes, a zero-length span and a negative descriptor. The ordinary default-print fixture calls rt_println_str and returned success on /dev/full in the original controls.

At release source f4750f2307436172f4bb7702d96512bb93f93b1a, the C runtime's rt_string_bytes intentionally constructs a mutable tagged-word array. Its existing text/data-pointer selfcheck checks those tagged elements. The descriptor wrapper accepts packed or generic arrays, validates capacity and can report allocation failure. MIR's existing literal-output shortcut emits a unit-returning print operation. Applying the checked-span component to a normal application requires a proof that the literal byte view can bypass observable allocation behavior or a separately defined checked text-span API. The component tests only the native checked-write boundary.

All measured executables used the retained Linux inputs from compiler source 676eb35f. The three normal application identities match the startup report. No additional startup timing was taken. Adjacent TSV files record all ELF section sizes, the selected symbols, direct disassembly edges, fixed object digests, executable identities and component controls. A zero in the symbol inventory means the symbol was absent.

## Checked text-span API work item

An unexported library prototype called the existing string byte-length and data-pointer accessors, then the checked descriptor writer. With the retained LLVM compiler, its ordinary build wrote the expected bytes for an embedded-NUL literal, a concatenated string containing NUL and non-ASCII text. It also passed empty and invalid-descriptor checks and returned 1 on /dev/full. This multi-case probe was 60,040 bytes.

The same accessors received identical A-NUL-B storage in a second component, first as a bare unregistered pointer and then as an owned runtime text. Both writes reported success. Stdout was `41 41 00 42`; preserving both spans requires `41 00 42 41 00 42`. The C runtime obtains a bare pointer's length with strlen. The successful single-producer controls therefore cannot establish a portable library implementation.

Before exposing a checked text descriptor API, establish an independent byte extent at the producing boundary for every supported representation, preserve its owner through the synchronous write, and pass the bare-pointer and owned-text cases with identical bytes. Retain the existing failure behavior for public byte-array and Stdout entry points. The hosted text/bytes fixture exercises the already-supported explicit counted raw and owned spans, including empty spans and descriptor errors, in both C provider link orders.
