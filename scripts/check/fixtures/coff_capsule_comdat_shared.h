/* Compile both C++ translation units with the qualified MSVC producer /Gy /Gw.
   The inline function and selectany data require genuine COMDAT selection;
   the volatile stack slot also requests ordinary AMD64 unwind metadata. */
__declspec(selectany) int capsule_comdat_data = 17;
__declspec(noinline) inline int capsule_comdat_function(int value) {
    volatile int stack_value = value + capsule_comdat_data;
    return stack_value;
}
