/* Separate object prevents the assembler folding a same-object weak branch. */
extern int capsule_weak_alias(void);
int capsule_public_weak_entry(void) { return capsule_weak_alias(); }
