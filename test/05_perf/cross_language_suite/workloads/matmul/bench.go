package main

import "fmt"

func main() {
	const n = 120
	const nn = n * n
	a := make([]float64, nn)
	b := make([]float64, nn)
	c := make([]float64, nn)
	tmp := 1.0 / float64(n) / float64(n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			a[i*n+j] = tmp * float64(i-j) * float64(i+j)
			b[i*n+j] = tmp * (float64(j-i) + 1.0) * (float64(i+j) + 1.0)
		}
	}
	for i := 0; i < n; i++ {
		row := i * n
		for k := 0; k < n; k++ {
			aik := a[row+k]
			bk := k * n
			for j := 0; j < n; j++ {
				c[row+j] += aik * b[bk+j]
			}
		}
	}
	sum := 0.0
	for i := 0; i < nn; i++ {
		sum += c[i]
	}
	fmt.Printf("matmul=%d\n", int64(sum*1000.0))
}
