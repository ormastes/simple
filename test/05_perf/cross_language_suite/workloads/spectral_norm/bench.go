package main

import (
	"fmt"
	"math"
)

func evalA(i, j int) float64 {
	ij := i + j
	return 1.0 / float64(ij*(ij+1)/2+i+1)
}

func multAv(n int, v, av []float64) {
	for i := 0; i < n; i++ {
		s := 0.0
		for j := 0; j < n; j++ {
			s += evalA(i, j) * v[j]
		}
		av[i] = s
	}
}

func multAtv(n int, v, atv []float64) {
	for i := 0; i < n; i++ {
		s := 0.0
		for j := 0; j < n; j++ {
			s += evalA(j, i) * v[j]
		}
		atv[i] = s
	}
}

func multAtAv(n int, v, tmp, out []float64) {
	multAv(n, v, tmp)
	multAtv(n, tmp, out)
}

func main() {
	const N = 200
	u := make([]float64, N)
	v := make([]float64, N)
	tmp := make([]float64, N)
	for i := range u {
		u[i] = 1.0
	}
	for it := 0; it < 10; it++ {
		multAtAv(N, u, tmp, v)
		multAtAv(N, v, tmp, u)
	}
	vbv, vv := 0.0, 0.0
	for i := 0; i < N; i++ {
		vbv += u[i] * v[i]
		vv += v[i] * v[i]
	}
	fmt.Printf("spectral=%d\n", int64(math.Sqrt(vbv/vv)*1000000.0))
}
