<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# slang

> In-tree copy of [ormastes/slang](https://github.com/ormastes/slang); the standalone repository is the source of truth.

OpenAI-compatible LLM serving engine (pure-Simple and ggml backends) for Simple and SimpleOS.

Renamed from `ormastes/svllm` and unified with `slang` into one LLM server.

Part of the [Simple](https://github.com/ormastes/simple) ecosystem; see also [simply](https://github.com/ormastes/simply).

This directory holds the standalone service entry point and status notes. The reusable engine library (`src/lib/gc_async_mut/slang/`), packer CLI (`src/app/slang_pack/`), in-tree server (`src/app/slang_server/`), and test suite live in [`ormastes/simple`](https://github.com/ormastes/simple).

## Status

**Unified OpenAI-compatible server through Phase A6** (with resident serial engine, exact/tree prefix caching, pure-Simple Llama runner, and ggml backend). See [`doc/STATUS.md`](doc/STATUS.md).

## Quick start

```sh
simple run src/bin/slang.spl -- --help
simple run src/bin/slang.spl -- serve --plaintext-development \
    --models=<dir> --model=<id> --host=127.0.0.1 --port=8721
```

## Layout

```
src/bin/slang.spl         # unified service entry point
doc/STATUS.md             # phase status
doc/08_tracking/README.md # tracking provenance (in standalone repo)
```

## License

MIT, see [LICENSE](LICENSE).
