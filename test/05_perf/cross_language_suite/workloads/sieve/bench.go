package main

import "fmt"

func main() {
	const LIMIT = 500000
	flags := make([]uint8, LIMIT+1)
	var totalCnt, lastPrime int64
	for r := 0; r < 3; r++ {
		for i := range flags {
			flags[i] = 1
		}
		flags[0], flags[1] = 0, 0
		for p := 2; p*p <= LIMIT; p++ {
			if flags[p] != 0 {
				for m := p * p; m <= LIMIT; m += p {
					flags[m] = 0
				}
			}
		}
		var cnt, last int64
		for i := 2; i <= LIMIT; i++ {
			if flags[i] != 0 {
				cnt++
				last = int64(i)
			}
		}
		totalCnt += cnt
		lastPrime = last
	}
	fmt.Printf("sieve=%d,%d\n", totalCnt, lastPrime)
}
