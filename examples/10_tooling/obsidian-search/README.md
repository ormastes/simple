<p align="center"><img src="https://raw.githubusercontent.com/ormastes/simple/release/1.0.0/assets/brand/simple-iceman.svg" width="72" alt="Simple"></p>

# simple-obsidian-tools

> In-tree copy of [ormastes/simple_obsidian_tools](https://github.com/ormastes/simple_obsidian_tools); the standalone repository is the source of truth.

An MCP server, written in Simple, that searches and manages an Obsidian vault using hybrid BM25 and link-graph ranking.

Part of the [Simple](https://github.com/ormastes/simple) ecosystem (see also [simply](https://github.com/ormastes/simply)).

## Status

Version 0.1.0. Speaks MCP over stdio. The index is held in memory; known limitations are listed in [doc/bug/obsidian_search_limitations.md](doc/bug/obsidian_search_limitations.md).

## Requirements

- The `simple` compiler/runtime on your `PATH`
- An Obsidian vault (a directory of `.md` notes)

## Quick start

```bash
OBSIDIAN_VAULT_PATH=/path/to/vault simple run src/main.spl
```

Register it with an MCP client using [config/mcp.sdn](config/mcp.sdn) (command `simple`, args `run src/main.spl`, stdio).

## Tools

- Search: `search_vault`, `fuzzy_search`, `search_by_tag`, `search_by_date`, `search_tasks`, `search_decisions`, `search_with_aliases`, `explain_search`
- Graph: `find_backlinks`, `find_forward_links`, `find_related`, `find_authoritative_docs`, `graph_walk`, `find_orphan_notes`
- Vault: `read_note`, `batch_read_notes`, `list_files`, `vault_structure`, `vault_stats`, `reindex_vault`
- Write: `create_note`, `edit_note`, `delete_note`, `move_note`, `search_replace`
- Metadata and periodic notes: `manage_frontmatter`, `add_tags`, `remove_tags`, `rename_tag`, `daily_note`, `periodic_note`, `apply_template`

Write tools modify files in your vault; back it up first.

## Layout

```
src/main.spl   entry point
src/core/      scanner, parser, indexer, search, ranker, graph, analytics
src/mcp/       server, tool definitions and handlers
src/util/      JSON and query helpers
config/        MCP configuration
doc/           requirements, research, design, plan
test/          unit, integration, system specs and a sample vault
```

## Testing

```bash
simple test test/
```

## License

No license file is included in this directory yet.
