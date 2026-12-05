LIMIT = 500000
total_cnt = 0
last_prime = 0
for _ in range(3):
    flags = bytearray([1]) * (LIMIT + 1)
    flags[0] = 0
    flags[1] = 0
    p = 2
    while p * p <= LIMIT:
        if flags[p]:
            flags[p * p : LIMIT + 1 : p] = bytearray(len(range(p * p, LIMIT + 1, p)))
        p += 1
    cnt = sum(flags)
    last = LIMIT
    while not flags[last]:
        last -= 1
    total_cnt += cnt
    last_prime = last
print(f"sieve={total_cnt},{last_prime}")
