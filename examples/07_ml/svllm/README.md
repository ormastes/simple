<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# svllm

> In-tree copy of [ormastes/svllm](https://github.com/ormastes/svllm); the standalone repository is the source of truth.

A vLLM-style LLM serving engine for Simple and SimpleOS.

Part of the [Simple](https://github.com/ormastes/simple) ecosystem; see also [simply](https://github.com/ormastes/simply).

This directory holds the service entry point and status notes. Unit specs for the planned library live in the main `simple` repo under `test/01_unit/lib/gc_async_mut/svllm/`.

## Status

Stub. `src/bin/svllm.spl` prints help and exits; the serving pipeline (KV cache, scheduler, batcher, OpenAI-compatible API) is not implemented yet. See `doc/STATUS.md`.

## Quick start

```sh
simple run src/bin/svllm.spl
```

## Layout

```
src/bin/svllm.spl   # service entry point
doc/STATUS.md       # project status
```

## License

MIT, see [LICENSE](LICENSE).
