<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# simple-deeplearning-study

> In-tree copy of [ormastes/simple_deeplearning_study](https://github.com/ormastes/simple_deeplearning_study); the standalone repository is the source of truth.

A from-scratch GPT-style transformer in Simple, following the structure of "Build a Large Language Model From Scratch" (Raschka), built on Simple's pure tensor library.

Part of the [Simple](https://github.com/ormastes/simple) ecosystem (see also [simply](https://github.com/ormastes/simply)).

## Requirements

- The `simple` compiler/runtime
- The Simple standard library (`std.pure.tensor`, `std.pure.tensor_ops`, `std.spec`)

Imports use the `examples.simple_deeplearning_study...` namespace. In this tree the project lives at `examples/07_ml/simple_deeplearning_study`; the standalone repository is meant to be placed at `examples/simple_deeplearning_study` inside a Simple checkout.

## Layout

```
lib/util/         math and tensor helpers
lib/prim/         linear, embedding, layer norm, GELU, dropout, softmax
lib/attention/    causal mask, self-attention, multi-head attention
lib/transformer/  feed-forward network, transformer block
lib/gpt/          GPT config and model
lib/tokenizer/    simple tokenizer
lib/dataset/      text dataset and data utilities
lib/training/     training loop, greedy generation
test/all_spec.spl master spec covering all of the above
```

## Testing

```bash
simple test examples/07_ml/simple_deeplearning_study/test/all_spec.spl
```

## License

No license file is included in this repository yet.
