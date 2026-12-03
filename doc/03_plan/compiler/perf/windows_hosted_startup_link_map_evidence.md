# Windows hosted startup link map

For an untimed x86-64 MSVC-ABI diagnostic build, set `SIMPLE_NATIVE_LINK_REPRODUCE_PATH` to a fresh absolute `.tar` filename in a private evidence directory. Use an isolated application cache and output so the external link executes. The selected `lld-link` command receives `/reproduce:<archive>` and `/lldmap:<archive>.map`. Check the neighboring receipt for the archive, map, linked output and linker SHA-256 values. Restore the ordinary environment before measuring build time.

An interrupted or failed link can leave a pending receipt. A complete receipt starts with `simple-native-link-reproduce-v1` and contains all four digests. Choose a new destination for a retry.

## Historical RC75 control

A separate diagnostic build used retained RC75 producer `7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a`. The installed linker accepted its native `LLD_REPRODUCE` and `_LINK_` environment options. The resulting x86-64 PE printed `windows native hello` and occupied 15,360 bytes. A direct linker control verified the explicit command-line switches. These controls exercised the linker independently of the new compiler forwarding path.

| Artifact | SHA-256 |
|---|---|
| lld-link.exe | d29037dc2a9477ef8a28d28e3e087e7e8bc902b1744061b7b9b0915046a96418 |
| PE | 8c49fdfc81d55e892b20420101e92019def818763d3528b33b6255125593537d |
| Link archive | 1f14c9b577d891f526156ee65c1380aa814ead6610b5f3a9098768467a1f955b |
| LLD map | 69bd8324377c77f0a826d50bde402c389171baf7ba24e34c681d8ad75d0d8c32 |

The archived entry object contains AMD64 REL32 relocations to `spl_init_args`, `__simple_startup_before_main`, `__simple_runtime_init`, `__simple_main` and `__simple_runtime_shutdown`. The map attributes 289 bytes of input text to the section containing `spl_init_args`, 635 to the pre-main hook and 321 to `simple_startup_load_aspect_pack`. Those section sizes describe this link and exclude transitive code and data. The six mapped sections from the file-view and disk-headroom objects contributed zero bytes. A strict-profile experiment must retain crash initialization and qualify extension suppression before removing either startup root.
