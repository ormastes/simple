# GUI renderer committed text

Run the [committed text SSpec](../../../../../../../test/01_unit/lib/nogc_sync_mut/ui/gui_renderer_text_commit_spec.spl)
against the shared GUI renderer. These examples exercise the decoder used on
provider events. Qualify physical text and IME input separately in a native
window on each supported platform.

- **Multilingual commit.** Feed a single commit containing Latin text, Korean,
  a combining mark, and an emoji. Compare the complete text with the input.
- **Keyboard controls.** Refuse embedded Return and Delete in the text route.
  The window's keyboard event remains the owner of named key actions.
- **Atomic refusal.** Reject a truncated scalar and a commit over 4,096 bytes
  without delivering a prefix. Deliver a valid commit at the limit in full.
