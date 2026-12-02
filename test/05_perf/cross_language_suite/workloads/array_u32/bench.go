package main

import (
	"fmt"
	"os"
	"strconv"
)

func main() {
	if len(os.Args) != 3 {
		os.Exit(2)
	}
	seed, errSeed := strconv.ParseUint(os.Args[1], 10, 32)
	count, errCount := strconv.ParseUint(os.Args[2], 10, 64)
	if errSeed != nil || errCount != nil || count > 2097152 ||
		strconv.FormatUint(seed, 10) != os.Args[1] || strconv.FormatUint(count, 10) != os.Args[2] {
		os.Exit(2)
	}
	values := make([]uint32, int(count))
	state := uint32(seed)
	for i := range values {
		state = state*1664525 + 1013904223
		values[i] = state
	}
	var sum, belowHalf, nonzero uint64
	for _, number := range values {
		sum += uint64(number)
		if number < 2147483648 {
			belowHalf++
		}
		if number != 0 {
			nonzero++
		}
	}
	fmt.Printf("array_u32=%d,%d,%d\n", sum, belowHalf, nonzero)
}
