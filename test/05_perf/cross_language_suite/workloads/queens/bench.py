N = 10
cols = [0] * N
d1 = [0] * (2 * N)
d2 = [0] * (2 * N)

def solve(row):
    if row == N:
        return 1
    tot = 0
    for c in range(N):
        i1 = row - c + N - 1
        i2 = row + c
        if not cols[c] and not d1[i1] and not d2[i2]:
            cols[c] = d1[i1] = d2[i2] = 1
            tot += solve(row + 1)
            cols[c] = d1[i1] = d2[i2] = 0
    return tot

acc = sum(solve(0) for _ in range(5))
print(f"queens={acc}")
