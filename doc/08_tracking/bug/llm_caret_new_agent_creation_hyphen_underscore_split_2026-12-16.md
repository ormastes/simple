# llm_caret: one package split across `new-agent-creation/` and `new_agent_creation/`

- **Id:** llm_caret_new_agent_creation_hyphen_underscore_split_2026-12-16
- **Severity:** P3
- **Status:** open (filed, not fixed)
- **Related:** `dot_dir_entry_import_fallback_collision_2026-07-24.md` (first noted there)

## Symptom

`src/app/llm_caret/claude_full/components/agents/` holds two directories
that sanitize to the same module prefix (`-` becomes `_`):

- `new_agent_creation/CreateAgentWizard.spl` and `new_agent_creation/wizard_steps/*.spl` (11 steps);
- `new-agent-creation/wizard-steps/GenerateStep.spl` (only file).

As of 2026-12-16 no leaf collides: `GenerateStep` exists only in the hyphen
copy. So native-build does not refuse it today. But the package
`...agents.new_agent_creation.wizard_steps` is physically split, and the hyphen
spelling is not importable as written. Adding any same-named step to the hyphen
tree reproduces the native module-name collision class.

## Fix direction

Move `GenerateStep.spl` into `new_agent_creation/wizard_steps/` and delete the
hyphen tree, after checking its importers.
