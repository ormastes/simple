# Shared Markdown bold action

[Executable SSpec](../../../../../test/01_unit/app/editor/markdown_host_action_spec.spl) covers REQ-IDE-EXT-KERNEL-L1.

1. Start Studio with a plain document. Verify the command is registered, formatting is refused, and Markdown stays inactive.
2. Switch the document language to Markdown. Format `sample` in a two-line buffer. The shared extension host must activate and the active buffer must contain `**sample** | note` followed by `next`.
3. Move the cursor inside the marked word and run the action again. Verify the document’s own buffer also reflects the removal of the markers.

This exercises the same action used by the terminal palette and native IDE. Window input and presentation have separate installed checks.
