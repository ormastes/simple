import sys

if len(sys.argv) != 2:
    sys.exit(2)
try:
    count = int(sys.argv[1])
except ValueError:
    sys.exit(2)
if not 0 <= count <= 1000000 or str(count) != sys.argv[1]:
    sys.exit(2)
pattern = bytes((97,237,149,156,240,159,153,130,101,204,129,90,32))
offsets = (0,1,4,8,11,12,13)
length = count // 6 * 13 + offsets[count % 6]
buffer = bytearray(length)
written = 0
for i in range(count):
    fragment = i % 6
    for j in range(offsets[fragment], offsets[fragment+1]):
        buffer[written] = pattern[j]
        written += 1
checksum = 0

offset = scalars = hits = 0
last = -1
while offset < length:
    first = buffer[offset]
    scalar, width = first, 1
    if first >= 240:
        width, scalar = 4, first % 8
    elif first >= 224:
        width, scalar = 3, first % 16
    elif first >= 192:
        width, scalar = 2, first % 32
    for j in range(1, width):
        scalar = scalar * 64 + buffer[offset+j] % 64
    checksum = (checksum * 131 + scalar) % 1000000007
    if scalar == 128578:
        hits += 1
        last = scalars
    scalars += 1
    offset += width
print(f"scalar_count={scalars} hash={checksum} hits={hits} last={last}")
