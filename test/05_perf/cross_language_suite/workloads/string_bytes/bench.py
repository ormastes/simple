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

for byte in buffer:
    checksum = (checksum * 131 + byte) % 1000000007
print(f"text_bytes={length} hash={checksum}")
