import math

def eval_a(i, j):
    ij = i + j
    return 1.0 / ((ij * (ij + 1)) // 2 + i + 1)

def mult_av(n, v, av):
    for i in range(n):
        s = 0.0
        for j in range(n):
            s += eval_a(i, j) * v[j]
        av[i] = s

def mult_atv(n, v, atv):
    for i in range(n):
        s = 0.0
        for j in range(n):
            s += eval_a(j, i) * v[j]
        atv[i] = s

def mult_atav(n, v, tmp, out):
    mult_av(n, v, tmp)
    mult_atv(n, tmp, out)

N = 200
u = [1.0] * N
v = [0.0] * N
tmp = [0.0] * N
for _ in range(10):
    mult_atav(N, u, tmp, v)
    mult_atav(N, v, tmp, u)
vbv = sum(u[i] * v[i] for i in range(N))
vv = sum(v[i] * v[i] for i in range(N))
print(f"spectral={int(math.sqrt(vbv / vv) * 1000000.0)}")
