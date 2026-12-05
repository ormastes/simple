parts = []
for i in range(5000):
    r = (i * 17) % 256
    g = (i * 31) % 256
    b = (i * 47) % 256
    parts.append(f"\x1b[38;2;{r};{g};{b}mcell_{i}\x1b[0m\n")
data = "".join(parts).encode("utf-8")
chk = 0
for by in data:
    chk = (chk * 31 + by) % 1000000007
print(f"term_ansi={len(data)},{chk}")
