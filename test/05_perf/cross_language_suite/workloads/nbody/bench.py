import math

pi = 3.141592653589793
solar_mass = 4.0 * pi * pi
days_per_year = 365.24
px = [0.0, 4.84143144246472090e+00, 8.34336671824457987e+00, 1.28943695621391310e+01, 1.53796971148509165e+01]
py = [0.0, -1.16032004402742839e+00, 4.12479856412430479e+00, -1.51111514016986312e+01, -2.59193146099879641e+01]
pz = [0.0, -1.03622044471123109e-01, -4.03523417114321381e-01, -2.23307578892655734e-01, 1.79258772950371181e-01]
vx = [0.0, 1.66007664274403694e-03 * days_per_year, -2.76742510726862411e-03 * days_per_year, 2.96460137564761618e-03 * days_per_year, 2.68067772490389322e-03 * days_per_year]
vy = [0.0, 7.69901118419740425e-03 * days_per_year, 4.99852801234917238e-03 * days_per_year, 2.37847173959480950e-03 * days_per_year, 1.62824170038242295e-03 * days_per_year]
vz = [0.0, -6.90460016972063023e-05 * days_per_year, 2.30417297573763929e-05 * days_per_year, -2.96589568540237556e-05 * days_per_year, -9.51592254519715870e-05 * days_per_year]
mass = [solar_mass, 9.54791938424326609e-04 * solar_mass, 2.85885980666130812e-04 * solar_mass, 4.36624404335156298e-05 * solar_mass, 5.15138902046611451e-05 * solar_mass]
ox = sum(vx[k] * mass[k] for k in range(5))
oy = sum(vy[k] * mass[k] for k in range(5))
oz = sum(vz[k] * mass[k] for k in range(5))
vx[0] = -ox / solar_mass
vy[0] = -oy / solar_mass
vz[0] = -oz / solar_mass
dt = 0.01
sqrt = math.sqrt
for _ in range(200000):
    for i in range(5):
        pxi, pyi, pzi = px[i], py[i], pz[i]
        for j in range(i + 1, 5):
            dx = pxi - px[j]
            dy = pyi - py[j]
            dz = pzi - pz[j]
            d2 = dx * dx + dy * dy + dz * dz
            mag = dt / (d2 * sqrt(d2))
            mi = mass[i] * mag
            mj = mass[j] * mag
            vx[i] -= dx * mj
            vy[i] -= dy * mj
            vz[i] -= dz * mj
            vx[j] += dx * mi
            vy[j] += dy * mi
            vz[j] += dz * mi
    for i in range(5):
        px[i] += dt * vx[i]
        py[i] += dt * vy[i]
        pz[i] += dt * vz[i]
e = 0.0
for i in range(5):
    e += 0.5 * mass[i] * (vx[i] * vx[i] + vy[i] * vy[i] + vz[i] * vz[i])
    for j in range(i + 1, 5):
        dx = px[i] - px[j]
        dy = py[i] - py[j]
        dz = pz[i] - pz[j]
        e -= (mass[i] * mass[j]) / sqrt(dx * dx + dy * dy + dz * dz)
print(f"nbody={int(e * 1000000.0)}")
