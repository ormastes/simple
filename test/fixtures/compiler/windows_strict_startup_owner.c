static volatile int initialized;

void __module_init_probe(void) {
    initialized = 1;
}

#ifdef CUSTOM_STARTUP
int __simple_startup_before_main(int argc, char **argv) {
    return argc > 0 && argv != 0;
}
#endif
