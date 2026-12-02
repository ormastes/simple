import sys

if len(sys.argv) != 3:
    sys.exit(2)
try:
    seed, count = map(int, sys.argv[1:])
except ValueError:
    sys.exit(2)
if str(seed) != sys.argv[1] or str(count) != sys.argv[2]:
    sys.exit(2)
if not 0 <= seed <= 0xFFFFFFFF or not 0 <= count <= 10_000_000:
    sys.exit(2)

state = seed
for _ in range(count):
    state = (state * 1664525 + 1013904223) & 0xFFFFFFFF
print(f"lcg_u32={state}")
