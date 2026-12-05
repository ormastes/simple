package main

import (
	"fmt"
	"os"
	"sync"
	"syscall"
)

func worker(wid int, dir string, out *int64, wg *sync.WaitGroup) {
	defer wg.Done()
	path := fmt.Sprintf("%s/async_io_go_w%d.dat", dir, wid)
	block := make([]byte, 1024)
	for i := range block {
		block[i] = 'A'
	}
	fd, _ := syscall.Open(path, syscall.O_CREAT|syscall.O_TRUNC|syscall.O_RDWR, 0644)
	for k := 0; k < 16; k++ {
		syscall.Write(fd, block)
	}
	syscall.Seek(fd, 0, 0)
	buf := make([]byte, 16384)
	off := 0
	for off < len(buf) {
		n, err := syscall.Read(fd, buf[off:])
		if n <= 0 || err != nil {
			break
		}
		off += n
	}
	syscall.Close(fd)
	syscall.Unlink(path)
	var s int64
	for i := 0; i < off; i++ {
		s += int64(buf[i])
	}
	*out = s
}

func main() {
	dir := os.Getenv("BENCH_ASYNC_DIR")
	if dir == "" {
		dir = "/tmp"
	}
	var sums [4]int64
	var wg sync.WaitGroup
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go worker(i, dir, &sums[i], &wg)
	}
	wg.Wait()
	var total int64
	for i := 0; i < 4; i++ {
		total += sums[i]
	}
	fmt.Printf("async_io=%d\n", total)
}
