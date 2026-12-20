extern int capsule_comdat_a(void);
extern int capsule_comdat_b(void);
int main(void) { return capsule_comdat_a() == 20 && capsule_comdat_b() == 22 ? 0 : 92; }
