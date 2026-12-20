N = 25000
arr = []
s = 1234567
for _ in range(N):
    s = (s * 48271) % 2147483647
    arr.append(s)
arr.sort()
chk = 0
for x in arr:
    chk = (chk * 131 + x) % 1000000007
print(f"sort_chk={chk}")
