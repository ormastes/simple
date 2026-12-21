<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# Simple LLM CLI Tools

> In-tree copy of [ormastes/simple-llm-cli-tools](https://github.com/ormastes/simple-llm-cli-tools); the standalone repository is the source of truth.

Part of the [Simple](https://github.com/ormastes/simple) ecosystem (see also [simply](https://github.com/ormastes/simply)).

LLM CLI wrapper library for the Simple language. Provides unified access to multiple LLM CLI tools as programmatic APIs.

## Supported Providers

| Provider | CLI Binary | Skip Permissions Flag |
|----------|-----------|----------------------|
| `claude_cli` | `claude` | `--dangerously-skip-permissions` |
| `codex_cli` | `codex` | `--full-auto` + `--sandbox off` |
| `gemini_cli` | `gemini` | `--sandbox off` |
| `claude_api` | (HTTP) | N/A |
| `openai` | (HTTP) | N/A |
| `openai_compat` | (HTTP) | N/A |

## Directory Structure

```
src/lib/nogc_async_mut/llm/   # Library source
test/unit/app/llm_caret/       # Unit tests (pure functions, no CLI needed)
test/system/llm/               # System tests (requires CLI binaries)
doc/                           # Documentation and research
```

## Usage

Copy `src/lib/nogc_async_mut/llm/` into your Simple project's `src/lib/` directory.

```simple
use std.nogc_async_mut.llm.mod.{llm_init_defaults, llm_chat, llm_clear}

llm_init_defaults()
val response = llm_chat("What is 2 + 2?")
print response
```

### Switch Provider

```simple
use std.nogc_async_mut.llm.mod.{llm_init, llm_chat, llm_set_cli_path}

llm_init("codex_cli", "o4-mini")
llm_set_cli_path("codex")
val response = llm_chat("What is 2 + 2?")
```

## Testing

```bash
# Unit tests (no CLI binary needed)
bin/simple test test/unit/app/llm_caret/

# System tests (requires claude/codex/gemini CLI)
bin/simple test test/system/llm/
```

## License and legal

See `doc/research/claude_cli_api_wrapper_legality.md` for Anthropic's policy on CLI automation.
Using API key authentication is recommended for production/automation use.

No license file is included in this directory yet.
