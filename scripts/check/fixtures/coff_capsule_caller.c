/* Native fixture only; compile with the admitted MSVC producer. */
extern int capsule_private_function_with_long_name(int);
extern int capsule_private_data_with_long_name[3];
static volatile int duplicate_local = 3;
/* Force address-significance metadata and an ADDR64 relocation with addend 4. */
static int (*volatile private_function_pointer)(int) = capsule_private_function_with_long_name;
static int *volatile private_data_pointer = &capsule_private_data_with_long_name[1];
int capsule_public_entry(void) {
    return private_function_pointer(duplicate_local) + *private_data_pointer + 5;
}
