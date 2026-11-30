package main

import "fmt"

func solve(row, n int, cols, d1, d2 []int) int64 {
	if row == n {
		return 1
	}
	var tot int64
	for c := 0; c < n; c++ {
		i1, i2 := row-c+n-1, row+c
		if cols[c] == 0 && d1[i1] == 0 && d2[i2] == 0 {
			cols[c], d1[i1], d2[i2] = 1, 1, 1
			tot += solve(row+1, n, cols, d1, d2)
			cols[c], d1[i1], d2[i2] = 0, 0, 0
		}
	}
	return tot
}

func main() {
	const N = 10
	cols := make([]int, N)
	d1 := make([]int, 2*N)
	d2 := make([]int, 2*N)
	var acc int64
	for r := 0; r < 5; r++ {
		acc += solve(0, N, cols, d1, d2)
	}
	fmt.Printf("queens=%d\n", acc)
}
