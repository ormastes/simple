/* Duplicate local name must remain object-private after relocation remap. */
static volatile int duplicate_local = 7;
int capsule_private_data_with_long_name[3] = { 1, 11, 23 };
int capsule_private_function_with_long_name(int value) {
    return value + duplicate_local;
}
