//! One absolute deadline covers X11 setup and all socket I/O. DefaultStream
//! already uses nonblocking reads and writes but its poll waits indefinitely.
use rustix::{
    event::{poll, PollFd, PollFlags},
    io::Errno,
    net::{connect, socket_with, AddressFamily, SocketAddrUnix, SocketFlags, SocketType},
};
use std::{io, os::unix::net::UnixStream, time::Instant};
use x11rb::{
    rust_connection::{DefaultStream, PollMode, RustConnection, Stream},
    utils::RawFdContainer,
};
use x11rb_protocol::{
    parse_display::{parse_display_with_file_exists_callback, ParsedDisplay},
    xauth::get_auth,
};

pub(super) struct TimedStream {
    inner: DefaultStream,
    until: Instant,
}

fn remaining(until: Instant) -> io::Result<std::time::Duration> {
    until
        .checked_duration_since(Instant::now())
        .ok_or(io::ErrorKind::TimedOut.into())
}

impl Stream for TimedStream {
    fn poll(&self, mode: PollMode) -> io::Result<()> {
        let mut flags = PollFlags::empty();
        if mode.readable() {
            flags |= PollFlags::IN;
        }
        if mode.writable() {
            flags |= PollFlags::OUT;
        }
        let mut fds = [PollFd::new(&self.inner, flags)];
        loop {
            let timeout = remaining(self.until)?
                .try_into()
                .map_err(|_| io::ErrorKind::InvalidInput)?;
            match poll(&mut fds, Some(&timeout)) {
                Ok(0) => return Err(io::ErrorKind::TimedOut.into()),
                Ok(_) => return Ok(()),
                Err(Errno::INTR) => continue,
                Err(e) => return Err(e.into()),
            }
        }
    }
    fn read(&self, buf: &mut [u8], fds: &mut Vec<RawFdContainer>) -> io::Result<usize> {
        remaining(self.until)?;
        self.inner.read(buf, fds)
    }
    fn write(&self, buf: &[u8], fds: &mut Vec<RawFdContainer>) -> io::Result<usize> {
        remaining(self.until)?;
        self.inner.write(buf, fds)
    }
}

fn local_display(name: &str) -> Option<ParsedDisplay> {
    // No filesystem probing on the UI thread. Reject TCP and remote hosts.
    let name = if name.starts_with("unix:") {
        &name[4..]
    } else {
        name
    };
    let display = parse_display_with_file_exists_callback(name, |_| false).ok()?;
    if !matches!(display.protocol.as_deref(), None | Some("unix"))
        || !matches!(display.host.as_str(), "" | "unix")
    {
        return None;
    }
    Some(display)
}

pub(super) fn display() -> Option<ParsedDisplay> {
    local_display(&std::env::var("DISPLAY").ok()?)
}

fn open(addr: SocketAddrUnix, until: Instant) -> io::Result<UnixStream> {
    remaining(until)?;
    let fd = socket_with(
        AddressFamily::UNIX,
        SocketType::STREAM,
        SocketFlags::NONBLOCK | SocketFlags::CLOEXEC,
        None,
    )?;
    // A full local backlog fails immediately. Do not wait or retry it.
    connect(&fd, &addr)?;
    Ok(fd.into())
}

pub(super) fn connection(
    display: ParsedDisplay,
    until: Instant,
) -> Option<(RustConnection<TimedStream>, usize)> {
    let path = format!("/tmp/.X11-unix/X{}", display.display);
    let socket = SocketAddrUnix::new_abstract_name(path.as_bytes())
        .map_err(io::Error::from)
        .and_then(|addr| open(addr, until))
        .or_else(|_| open(SocketAddrUnix::new(path)?, until))
        .ok()?;
    let (inner, (family, address)) = DefaultStream::from_unix_stream(socket).ok()?;
    // Use x11rb's normal local authority selection, including MIT-MAGIC-COOKIE.
    let (name, data) = get_auth(family, &address, display.display)
        .ok()
        .flatten()
        .unwrap_or_default();
    let screen = usize::from(display.screen);
    let conn = RustConnection::connect_to_stream_with_auth_info(
        TimedStream { inner, until },
        screen,
        name,
        data,
    )
    .ok()?;
    Some((conn, screen))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        io::{Read, Write},
        time::Duration,
    };

    #[test]
    fn local_display_only() {
        assert!(local_display(":42.0").is_some());
        assert!(local_display("unix:43").is_some());
        for remote in ["tcp/localhost:0", "localhost:10", "remote:5", "invalid"] {
            assert!(local_display(remote).is_none());
        }
    }

    #[test]
    fn setup_deadline_includes_silence_and_partial_replies() {
        for partial in [false, true] {
            let (client, mut peer) = UnixStream::pair().unwrap();
            peer.set_read_timeout(Some(Duration::from_secs(1))).unwrap();
            let until = Instant::now() + Duration::from_millis(120);
            let thread = std::thread::spawn(move || {
                let (inner, _) = DefaultStream::from_unix_stream(client).unwrap();
                let stream = TimedStream { inner, until };
                assert!(RustConnection::connect_to_stream(stream, 0).is_err());
            });
            let mut header = [0; 12];
            peer.read_exact(&mut header).unwrap();
            if partial {
                for byte in [1, 0, 11, 0] {
                    std::thread::sleep(Duration::from_millis(20));
                    peer.write_all(&[byte]).unwrap();
                }
            }
            let mut byte = [0];
            assert_eq!(peer.read(&mut byte).unwrap(), 0);
            thread.join().unwrap();
            assert!(Instant::now() >= until);
            assert!(until.elapsed() < Duration::from_millis(70));
        }
    }

    #[test]
    fn backpressured_write_expires() {
        let (client, _peer) = UnixStream::pair().unwrap();
        let (inner, _) = DefaultStream::from_unix_stream(client).unwrap();
        let stream = TimedStream {
            inner,
            until: Instant::now() + Duration::from_millis(100),
        };
        let mut fds = Vec::new();
        let buf = [0; 32768];
        loop {
            match stream.write(&buf, &mut fds) {
                Ok(n) if n > 0 => continue,
                Err(err) if err.kind() == io::ErrorKind::WouldBlock => break,
                _ => panic!("expected write pressure"),
            }
        }
        assert_eq!(
            stream.poll(PollMode::Writable).unwrap_err().kind(),
            io::ErrorKind::TimedOut
        );
        assert_eq!(
            stream.write(&buf, &mut fds).unwrap_err().kind(),
            io::ErrorKind::TimedOut
        );
    }
}
