package main

import (
	"fmt"
	"syscall"
)

func readExact(fd int, buf []byte) bool {
	off := 0
	for off < len(buf) {
		r, err := syscall.Read(fd, buf[off:])
		if r <= 0 || err != nil {
			return false
		}
		off += r
	}
	return true
}

func writeExact(fd int, buf []byte) bool {
	off := 0
	for off < len(buf) {
		w, err := syscall.Write(fd, buf[off:])
		if w <= 0 || err != nil {
			return false
		}
		off += w
	}
	return true
}

func server(lfd, iters int, done chan struct{}) {
	cfd, _, _ := syscall.Accept(lfd)
	syscall.SetsockoptInt(cfd, syscall.IPPROTO_TCP, syscall.TCP_NODELAY, 1)
	buf := make([]byte, 128)
	for i := 0; i < iters; i++ {
		if !readExact(cfd, buf) {
			break
		}
		if !writeExact(cfd, buf) {
			break
		}
	}
	syscall.Close(cfd)
	close(done)
}

func main() {
	lfd, _ := syscall.Socket(syscall.AF_INET, syscall.SOCK_STREAM, 0)
	syscall.Bind(lfd, &syscall.SockaddrInet4{Port: 0, Addr: [4]byte{127, 0, 0, 1}})
	syscall.Listen(lfd, 8)
	sa, _ := syscall.Getsockname(lfd)
	addr := sa.(*syscall.SockaddrInet4)

	done := make(chan struct{})
	go server(lfd, 500, done)

	cfd, _ := syscall.Socket(syscall.AF_INET, syscall.SOCK_STREAM, 0)
	syscall.Connect(cfd, &syscall.SockaddrInet4{Port: addr.Port, Addr: [4]byte{127, 0, 0, 1}})
	syscall.SetsockoptInt(cfd, syscall.IPPROTO_TCP, syscall.TCP_NODELAY, 1)

	msg := make([]byte, 128)
	rbuf := make([]byte, 128)
	hex := "0123456789abcdef"
	for i := 0; i < 127; i++ {
		msg[i] = hex[i%16]
	}
	msg[127] = '\n'

	var acc int64
	for i := 0; i < 500; i++ {
		writeExact(cfd, msg)
		if readExact(cfd, rbuf) {
			acc += 128
		}
	}
	syscall.Close(cfd)
	<-done
	syscall.Close(lfd)
	fmt.Printf("tcp_echo=%d\n", acc)
}
