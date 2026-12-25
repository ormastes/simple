# Test Writing Skill

## Bootstrap failure collection

The full-bootstrap test inventory includes Phase 1 whole tests; Phase 2's
compiler/interpreter/loader aggregate binaries for both LLVM and Cranelift
(six binaries); Phase 3 whole tools/library tests; and whole tests for both
Phase-2-produced and Phase-3-produced Phase 4 cohorts. Enumerate the real
registry before running cases and retain separate producer identities. Open
independent build/test branches after compile-and-run sanity according to the
[execution graph](../../../doc/07_guide/tooling/bootstrap_failure_collection.md#full-bootstrap-execution-graph).
After three unresolved repair cycles, record the canonical bug and a scoped
workaround or blocked dependency, preserve caches, and continue independent
work. A workaround never converts a failed assertion or zero tests into PASS;
the later rebuild must revisit and verify the original path.

During bootstrap collection, retain failing assertions and continue independent
shards. A crash blocks its dependent chain, not every suite. Report
FAILED/BLOCKED/SKIPPED/PASS with non-vacuous evidence and an unsuccessful
aggregate when required work fails or cannot run. Follow the
[shared collection policy](../../../doc/07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

## Critical Rules

- NEVER ignore/skip/comment-out failing tests without user approval
- ALWAYS fix root cause or ask user
- NEVER disable sdoctest (md-embedded tests) or spl_doctest (comment-embedded tests) — both must stay enabled in test_config defaults

## Running Tests

```bash
bin/simple test                          # All tests
bin/simple test path/to/spec.spl         # Single file
bin/simple test --list                   # List tests
bin/simple test --only-slow              # Slow tests
bin/simple test --tag=integration        # Filter by tag
```

## Container Testing

```bash
# Build image
docker build -t simple-test-isolation:latest -f tools/docker/Dockerfile.test-isolation .

# Run in container
docker run --rm -v $(pwd):/workspace:ro --memory=512m simple-test-isolation:latest test

# Docker Compose
docker-compose -f config/docker-compose.yml up unit-tests
docker-compose -f config/docker-compose.yml up all-tests

# Helper scripts
scripts/local-container-test.shs unit                       # Unit tests
scripts/local-container-test.shs quick path/to/spec.spl    # Single test
scripts/ci-test.sh                                         # CI-style
```

**Troubleshooting:** See `doc/07_guide/infra/testing/container_testing.md`

## Coverage Target Annotations

System tests (`test/03_system/`) **MUST** have `# @cover` at the top. See `/spipe` skill for format.
Bypass temporarily: `--no-cover-check`

## Spec Doc Generation

`bin/simple spec-gen [path]` extracts doc comments from `*_spec.spl` files into `doc/06_spec/`.
Generated specs preserve source path hierarchy and always end with `_spec.md`.
Path mapping: `test/01_unit/compiler/parser/x_spec.spl` -> `doc/06_spec/01_unit/compiler/parser/x_spec.md`
See `doc/06_spec/FILE.md` for generated-vs-manual rules.

## Writing BDD Tests

For a memory-bug regression, cover correctness and add a representative
performance limit or benchmark where it can be measured reliably. For a
performance regression, also cover peak memory or bounded growth. Record the
workload, producer, host, baseline and threshold; use calibrated tolerances and
dedicated benchmarks for noisy timing. If a reliable limit cannot yet be set,
record that gap explicitly rather than inventing a threshold or claiming a pass.

Tests in `test/` directory, use `*_spec.spl` naming. Use docstring markdown, NOT println().

```simple:skip
describe "Feature":
    """
    # Feature Module -- overview, usage examples.
    """
    context "when initialized":
        """Tests default initialization."""
        it "should have default value":
            """Default constructor -> value = 0."""
            val f = Feature(value: 0)
            expect(f.value).to_equal(0)
```

## Test Types

| Type | Syntax | Behavior |
|------|--------|----------|
| Regular | `it "..."` | Runs by default |
| Slow | `slow_it "..."` | Run with `--only-slow` |
| Skipped | `skip("name", "reason")` | Not yet implemented |

## Matchers (built-in only)

`to_equal(val)`, `to_be(val)`, `to_be_nil()`, `to_contain(item)`, `to_start_with(s)`, `to_end_with(s)`, `to_be_greater_than(n)`, `to_be_less_than(n)`

Do not use `to_be_true()` / `to_be_false()`. Assert concrete values, or use
`to_be(true/false)` only when the boolean itself is the behavior.

## Run Tracking

Results auto-tracked in `doc/08_tracking/test/test_db.sdn`.
```bash
bin/simple test --list-runs              # View history
bin/simple test --prune-runs=50          # Keep 50 most recent
```

## UI System Testing

Test TUI/Web UI via `UITestClient` over HTTP test API.

```text
use std.ui_test.client.{UITestClient}
val client = UITestClient.connect("127.0.0.1", port)?
client.wait_ready(5000)?
client.click("action_btn")?
client.check_text("status_label", "Saved")?
```

Start servers: `bin/simple ui web app.ui.sdn --port 9001 --test-api` (prints `SIMPLE_UI_TOKEN=...`; export it for the client)

Key files: `src/lib/nogc_sync_mut/ui_test/client.spl`, `src/app/ui.test_api/handler.spl`, `test/03_system/ui/helpers/ui_test_helpers.spl`

## SAML comment-embedded cases (`.saml`)

Alongside declared `test` blocks, a `.saml` `llm fn` carries cases in comments
adjacent to the declaration — parsed by `parse_example_comment`:

```
# example: ExtractResume("Grace Hopper, Rear Admiral") => name == "Grace Hopper"
# counter-example: ExtractResume("") => error
```

- Expectations are **predicates over the parsed result**, not a transcript of it.
  A full literal object dump makes the case brittle for reasons unrelated to the
  behaviour under test — the Python-doctest failure mode.
- A `# counter-example:` is required, not optional: it is the sabotage probe in
  declaration form, and `evidence_state` will not reach `red_proven` without one.
  `examples_only` and `unevidenced` are unfinished, same bar as a RED test.
- Naming: hyphen in the source comment (`counter-example`), underscore in the IR
  and analysis output (`counter_example`). Both spellings are load-bearing; grep
  for the one matching the layer you are in.
- `examples` is a reserved word in named-argument position — SAML fields use
  `example_cases` (`.claude/rules/language.md`).

Background: `doc/01_research/infra/llm/saml_ergonomics_research_2026-08-10.md`.

## See Also

- `/spipe` skill, `.claude/templates/spipe_template.spl`
- `doc/07_guide/infra/testing/testing.md`
