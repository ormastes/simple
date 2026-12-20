import sys
from array import array

if len(sys.argv) != 3:
    sys.exit(2)
try:
    seed, count = map(int, sys.argv[1:])
except ValueError:
    sys.exit(2)
if str(seed) != sys.argv[1] or str(count) != sys.argv[2]:
    sys.exit(2)
if not 0 <= seed <= 0xFFFFFFFF or not 0 <= count <= 2_097_152:
    sys.exit(2)

values = array("I", [0]) * count
if values.itemsize != 4:
    sys.exit(2)
state = seed
for i in range(count):
    state = (state * 1664525 + 1013904223) & 0xFFFFFFFF
    values[i] = state
sum_values = below_half = nonzero = 0
for number in values:
    sum_values += number
    below_half += number < 2147483648
    nonzero += number != 0
print(f"array_u32={sum_values},{below_half},{nonzero}")
