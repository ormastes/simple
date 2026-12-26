/* rt_array_insert of the arm64 boot runtime, with its own array allocation and push. */
#include <stdio.h>
static int fails;
#define CHECK(c) do { if (!(c)) { fails++; printf("FAIL line %d: %s\n", __LINE__, #c); } } while (0)
static RuntimeArray *A(RuntimeValue v) { return (RuntimeArray *)DECODE_PTR(v); }

int main(void) {
    RuntimeValue a = rt_array_new(4);
    CHECK(rt_array_insert(a, 0, ENCODE_INT(2)) == 1); /* into an empty array */
    CHECK(rt_array_insert(a, 0, ENCODE_INT(0)) == 1);
    CHECK(rt_array_insert(a, 1, ENCODE_INT(1)) == 1);
    CHECK(rt_array_insert(a, 3, ENCODE_INT(3)) == 1); /* at the end */
    CHECK(A(a)->len == 4);
    for (int i = 0; i < 4; i++) CHECK(A(a)->items[i] == ENCODE_INT(i));
    CHECK(rt_array_insert(a, 5, ENCODE_INT(9)) == 0 && rt_array_insert(a, -1, ENCODE_INT(9)) == 0);
    CHECK(rt_array_insert(ENCODE_INT(1), 0, ENCODE_INT(9)) == 0 && A(a)->len == 4);
#ifdef SIMPLEOS_ARM64_HOSTED_ARRAY_ABI
    /* The handle stays the same when the items get more room. */
    for (int i = 4; i < 300; i++) CHECK(rt_array_insert(a, 0, ENCODE_INT(i)) == 1);
    CHECK(A(a)->len == 300 && A(a)->items[0] == ENCODE_INT(299) && A(a)->items[299] == ENCODE_INT(3));
#endif
    return fails != 0;
}
