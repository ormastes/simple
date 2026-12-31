# Admitted Stage-2 Pure-Simple SHB Verification & Closure Evidence (2026-12-31)

## Authority Stage-2 Pure-Simple Binary

- **Platform:** `x86_64-unknown-linux-gnu`
- **Source SHA:** `450cc20116537d07f5683d6488f7f8ab20a372ca`
- **Candidate Binary:** `stage2/x86_64-unknown-linux-gnu/simple` (`2054 compiled, 0 failed`)
- **Candidate SHA-256:** `0ba51e2803ca0d654b31082a58c9676cb98aa53b1ef736ba6bec8502e89ec783`
- **Provenance Receipt:** `stage2-provenance: pure-simple` (`sha256=e5fac86a6d10740d771e3e3fb4d6ba57b2680f2f968e97a32860aca656b6cd50`)
- **Sanity Receipt:** `stage2-sanity: pass` (`sha256=734e842204dfed5c712e6d65b786eb5cd4d1f1bdb676be28e11045df666c037c`)

## Compiled Stage-2 SHB Probe (230-Module Closure)

Command:
```bash
SIMPLE_LIB=src SIMPLE_BINARY="$S2" "$S2" native-build --backend llvm --entry-closure \
  --entry build/s2_shb/shb_probe.spl --source build/s2_shb -o build/s2_shb/shb_probe_bin && \
./build/s2_shb/shb_probe_bin
```

Observed output:
```text
[build] phase=link state=succeeded unit_kind=objects done=230 total=230 remaining=0 succeeded=230 cached=0 failed=0 task_done=6 task_total=6
[native-build] Artifact published: build/s2_shb/shb_probe_bin
shb_probe ok1=true ok2=true ok3=true ok4=true ret=Dict<text,i64,>
SHB_PROBE_RC=0
```

## Closed Bugs (2)

1. **`shb_cache_process_file_never_parses_the_source_2026-12-25` (P2):**
   - `ok1=true`: After `reset_all_pools()`, `ast_reset()`, and parsing an unrelated module (`Unrelated`), `ShbCacheManager.process_file` parsed the target source, returned `SHB_CACHE_NEW`, and wrote `.shb` containing `Color` (`enums.len() == 1`, `enums[0].name == "Color"`).
   - `ok2=true`: Comment-only edit returned `SHB_CACHE_BODY_ONLY` with unchanged `interface_hash`.
   - `ok3=true`: Adding `Blue` variant within the same second returned `SHB_CACHE_INTERFACE` with `old_interface_hash == r1.interface_hash`.
2. **`shb_extractor_puts_type_numbers_into_text_fields_2026-12-25` (P2):**
   - `ok4=true`: Compiled `parse_extract_write_shb` wrote textual type signatures (`params[0].type_name == "text"`, `return_type == "Dict<text,i64,>"`, `error == ""`) and produced distinct `interface_hash` values when parameter type changed from `text` to `i64`.
