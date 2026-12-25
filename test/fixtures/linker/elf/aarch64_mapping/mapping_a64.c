// clang-23 --target=aarch64-linux-gnu -O1 -fPIC -fno-ident -fno-asynchronous-unwind-tables -c mapping_a64.c -o mapping_a64.o
// The assembler writes $x for .text and $d for .data and for .rodata.
static const int table[4] = {3, 5, 7, 11};
int counter = 4;
int pick(int i) { return table[i & 3] + counter; }
int main(void) { return pick(1) * 2; }
