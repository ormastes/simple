use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::thread;

fn main() {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let srv = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        let _ = stream.set_nodelay(true);
        let mut buf = [0u8; 128];
        for _ in 0..500 {
            stream.read_exact(&mut buf).unwrap();
            stream.write_all(&buf).unwrap();
        }
    });
    let mut client = TcpStream::connect(addr).unwrap();
    let _ = client.set_nodelay(true);
    let mut msg = [0u8; 128];
    let hex = b"0123456789abcdef";
    for i in 0..127 { msg[i] = hex[i % 16]; }
    msg[127] = b'\n';
    let mut rbuf = [0u8; 128];
    let mut acc: i64 = 0;
    for _ in 0..500 {
        client.write_all(&msg).unwrap();
        client.read_exact(&mut rbuf).unwrap();
        acc += 128;
    }
    drop(client);
    srv.join().unwrap();
    println!("tcp_echo={}", acc);
}
