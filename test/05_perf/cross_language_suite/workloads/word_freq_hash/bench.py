vocab = [f"word_{i}" for i in range(500)]
counts = {}
s = 1234567
for _ in range(30000):
    s = (s * 48271) % 2147483647
    w = vocab[s % 500]
    counts[w] = counts.get(w, 0) + 1
max_cnt = max(counts.values())
chk = 0
for c in counts.values():
    chk = (chk + c * c) % 1000000007
print(f"word_freq={len(counts)},{max_cnt},{chk}")
