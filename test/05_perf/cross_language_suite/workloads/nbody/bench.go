package main

import (
	"fmt"
	"math"
)

func main() {
	const pi = 3.141592653589793
	const solarMass = 4.0 * pi * pi
	const daysPerYear = 365.24
	px := [5]float64{0.0, 4.84143144246472090e+00, 8.34336671824457987e+00, 1.28943695621391310e+01, 1.53796971148509165e+01}
	py := [5]float64{0.0, -1.16032004402742839e+00, 4.12479856412430479e+00, -1.51111514016986312e+01, -2.59193146099879641e+01}
	pz := [5]float64{0.0, -1.03622044471123109e-01, -4.03523417114321381e-01, -2.23307578892655734e-01, 1.79258772950371181e-01}
	var dpy float64 = daysPerYear
	vx := [5]float64{0.0, 1.66007664274403694e-03 * dpy, -2.76742510726862411e-03 * dpy, 2.96460137564761618e-03 * dpy, 2.68067772490389322e-03 * dpy}
	vy := [5]float64{0.0, 7.69901118419740425e-03 * dpy, 4.99852801234917238e-03 * dpy, 2.37847173959480950e-03 * dpy, 1.62824170038242295e-03 * dpy}
	vz := [5]float64{0.0, -6.90460016972063023e-05 * dpy, 2.30417297573763929e-05 * dpy, -2.96589568540237556e-05 * dpy, -9.51592254519715870e-05 * dpy}
	var sm float64 = solarMass
	mass := [5]float64{sm, 9.54791938424326609e-04 * sm, 2.85885980666130812e-04 * sm, 4.36624404335156298e-05 * sm, 5.15138902046611451e-05 * sm}
	var ox, oy, oz float64
	for k := 0; k < 5; k++ {
		ox += vx[k] * mass[k]
		oy += vy[k] * mass[k]
		oz += vz[k] * mass[k]
	}
	vx[0] = -ox / sm
	vy[0] = -oy / sm
	vz[0] = -oz / sm
	const dt = 0.01
	for step := 0; step < 200000; step++ {
		for i := 0; i < 5; i++ {
			for j := i + 1; j < 5; j++ {
				dx, dy, dz := px[i]-px[j], py[i]-py[j], pz[i]-pz[j]
				d2 := dx*dx + dy*dy + dz*dz
				mag := dt / (d2 * math.Sqrt(d2))
				mi, mj := mass[i]*mag, mass[j]*mag
				vx[i] -= dx * mj
				vy[i] -= dy * mj
				vz[i] -= dz * mj
				vx[j] += dx * mi
				vy[j] += dy * mi
				vz[j] += dz * mi
			}
		}
		for i := 0; i < 5; i++ {
			px[i] += dt * vx[i]
			py[i] += dt * vy[i]
			pz[i] += dt * vz[i]
		}
	}
	e := 0.0
	for i := 0; i < 5; i++ {
		e += 0.5 * mass[i] * (vx[i]*vx[i] + vy[i]*vy[i] + vz[i]*vz[i])
		for j := i + 1; j < 5; j++ {
			dx, dy, dz := px[i]-px[j], py[i]-py[j], pz[i]-pz[j]
			e -= (mass[i] * mass[j]) / math.Sqrt(dx*dx+dy*dy+dz*dz)
		}
	}
	fmt.Printf("nbody=%d\n", int64(e*1000000.0))
}
