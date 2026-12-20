extern int capsule_public_weak_entry(void);
#ifndef EXPECTED
#define EXPECTED 23
#endif
int main(void) { return capsule_public_weak_entry() == EXPECTED ? 0 : 93; }
