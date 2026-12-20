s = 1234567
for _ in range(100000):
    s = (s * 48271) % 2147483647
print(f"loader_ok={s}")
