package main

import (
	"fmt"
	"os"
	"syscall"
)

func sumBuf(p []byte) int64 {
	var sum int64
	for _, b := range p {
		sum = (sum + int64(b)) % 2147483647
	}
	return sum
}

func main() {
	path := os.Getenv("BENCH_IO_FILE")
	if path == "" {
		path = "/tmp/simple_bench_mmap_fallback.txt"
	}
	var mmapChk, readChk int64
	for r := 0; r < 5; r++ {
		fd, _ := syscall.Open(path, syscall.O_RDONLY, 0)
		var st syscall.Stat_t
		syscall.Fstat(fd, &st)
		sz := int(st.Size)
		mp, err := syscall.Mmap(fd, 0, sz, syscall.PROT_READ, syscall.MAP_PRIVATE)
		if err == nil {
			mmapChk = (mmapChk + sumBuf(mp)) % 2147483647
			syscall.Munmap(mp)
		}
		syscall.Close(fd)

		fd, _ = syscall.Open(path, syscall.O_RDONLY, 0)
		buf := make([]byte, sz)
		off := 0
		for off < sz {
			n, err := syscall.Read(fd, buf[off:])
			if n <= 0 || err != nil {
				break
			}
			off += n
		}
		readChk = (readChk + sumBuf(buf[:off])) % 2147483647
		syscall.Close(fd)
	}
	fmt.Printf("file_io=%d,%d\n", mmapChk, readChk)
}
