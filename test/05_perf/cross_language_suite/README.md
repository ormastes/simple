# Expanded Cross-Language Benchmark Suite

17 checksum-verified workloads across Simple (`simple_native`, `simple_smf`, optional `simple_interp`), C, Rust, Go (`bench.go`), Node.js, Bun (same `bench.js`), Python, and Java (Java 8 `.class` generator + `javac` when installed). Unavailable toolchains are skipped explicitly as `unavailable`.

## Workloads

- **Benchmarks Game:** `nbody`, `spectral_norm`, `fannkuch`, `binary_trees`
- **Kostya / General:** `json_parse_serialize`, `matmul`, `word_freq_hash`, `sort_int64`, `dijkstra_graph`, `sha256_throughput`
- **Are We Fast Yet:** `sieve`, `queens`
- **Loader vs Java 8:** `smf_mmap_vs_java8_jre` (uses `gen_java_class.py` to emit valid Java 8 `BenchLoader.class` bytecode without requiring `javac`)
- **I/O (File / Net / Term):** `file_mmap_vs_read`, `async_file_io`, `tcp_echo_loopback`, `terminal_ansi_throughput`

## Usage

```sh
sh test/05_perf/cross_language_suite/run_suite.shs --quick
sh test/05_perf/cross_language_suite/run_suite.shs --runs 5 --warmups 1 --only nbody,sort_int64,smf_mmap_vs_java8_jre
```
