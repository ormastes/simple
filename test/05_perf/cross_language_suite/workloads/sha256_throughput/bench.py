import hashlib

buf = bytearray((i * 17 + 31) & 0xFF for i in range(65536))
acc0 = 0
acc1 = 0
for _ in range(4):
    d = hashlib.sha256(buf).digest()
    h0 = int.from_bytes(d[0:4], "big")
    h1 = int.from_bytes(d[4:8], "big")
    h7 = int.from_bytes(d[28:32], "big")
    acc0 ^= h0
    acc1 = (acc1 + (h1 ^ h7)) & 0xFFFFFFFF
    buf[0] = (buf[0] + 1) & 0xFF
print(f"sha256={acc0},{acc1}")
