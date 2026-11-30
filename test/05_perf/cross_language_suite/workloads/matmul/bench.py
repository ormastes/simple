N = 120
NN = N * N
tmp = 1.0 / N / N
a = [tmp * (i - j) * (i + j) for i in range(N) for j in range(N)]
b = [tmp * ((j - i) + 1.0) * ((i + j) + 1.0) for i in range(N) for j in range(N)]
c = [0.0] * NN
for i in range(N):
    row = i * N
    for k in range(N):
        aik = a[row + k]
        bk = k * N
        for j in range(N):
            c[row + j] += aik * b[bk + j]
print(f"matmul={int(sum(c) * 1000.0)}")
