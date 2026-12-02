struct Parser<'a> {
    data: &'a [u8],
    pos: usize,
}
impl Parser<'_> {
    fn ws(&self, mut i: usize) -> usize {
        while i < self.data.len() && matches!(self.data[i], 32 | 9 | 10 | 13) {
            i += 1
        }
        i
    }
    fn token(&mut self, t: &[u8]) -> bool {
        let i = self.ws(self.pos);
        if t.len() > self.data.len() - i || &self.data[i..i + t.len()] != t {
            return false;
        }
        self.pos = i + t.len();
        true
    }
    fn number(&mut self) -> Option<i64> {
        let mut i = self.ws(self.pos);
        let start = i;
        let mut v = 0i64;
        while i < self.data.len() && self.data[i].is_ascii_digit() {
            if i > start && self.data[start] == 48 {
                return None;
            }
            v = v * 10 + i64::from(self.data[i] - 48);
            if v > 2147483647 {
                return None;
            }
            i += 1
        }
        if i == start {
            return None;
        }
        self.pos = i;
        Some(v)
    }
}
fn parse(data: &[u8]) -> Option<Vec<i64>> {
    if data.len() > 16777216 {
        return None;
    }
    let mut p = Parser { data, pos: 0 };
    if !p.token(b"[") {
        return None;
    }
    let mut rows = vec![0i64];
    if p.token(b"]") {
        return if p.ws(p.pos) == data.len() {
            Some(rows)
        } else {
            None
        };
    }
    loop {
        if rows[0] >= 100000 || !p.token(b"{") || !p.token(b"\"id\"") || !p.token(b":") {
            return None;
        }
        let id = p.number()?;
        if !p.token(b",") || !p.token(b"\"name\"") || !p.token(b":") || !p.token(b"\"") {
            return None;
        }
        let head = rows.len();
        rows.extend([id, 0, 0, 0]);
        let mut n = 0;
        while p.pos < data.len() && data[p.pos] != 34 {
            let b = data[p.pos];
            if !matches!(b,b'a'..=b'z'|b'0'..=b'9'|b'_') || n >= 1024 {
                return None;
            }
            rows.push(i64::from(b));
            p.pos += 1;
            n += 1
        }
        if p.pos >= data.len() {
            return None;
        }
        p.pos += 1;
        if !p.token(b",") || !p.token(b"\"val\"") || !p.token(b":") {
            return None;
        }
        let v = p.number()?;
        if !p.token(b",") || !p.token(b"\"ok\"") || !p.token(b":") {
            return None;
        }
        let flag = if p.token(b"true") {
            1
        } else if p.token(b"false") {
            0
        } else {
            return None;
        };
        if !p.token(b"}") {
            return None;
        }
        rows[head + 1] = v;
        rows[head + 2] = flag;
        rows[head + 3] = n;
        rows[0] += 1;
        if p.token(b"]") {
            return if p.ws(p.pos) == data.len() {
                Some(rows)
            } else {
                None
            };
        }
        if !p.token(b",") {
            return None;
        }
    }
}
fn main() {
    let args: Vec<String> = match std::env::args_os()
        .map(|arg| arg.into_string())
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(args) => args,
        Err(_) => std::process::exit(2),
    };
    let data = if args.len() == 2 {
        let n = match args[1].parse::<u64>() {
            Ok(v) if v <= 100000 && v.to_string() == args[1] => v,
            _ => std::process::exit(2),
        };
        let mut data = vec![b'['];
        for i in 0..n {
            if i > 0 {
                data.push(b',')
            }
            data.extend(
                format!(
                    "{{\"id\":{},\"name\":\"item_{}\",\"val\":{},\"ok\":{}}}",
                    i,
                    i,
                    (i * 37 + 13) % 1000,
                    i % 2 == 0
                )
                .bytes(),
            );
        }
        data.push(b']');
        data
    } else if args.len() == 3 && args[1] == "--json" {
        args[2].as_bytes().to_vec()
    } else {
        std::process::exit(2)
    };
    let rows = match parse(&data) {
        Some(v) => v,
        None => std::process::exit(2),
    };
    if args.len() == 3 {
        println!(
            "json_values={}",
            rows.iter()
                .map(|v| v.to_string())
                .collect::<Vec<_>>()
                .join(",")
        );
        return;
    }
    let mut d = 0i64;
    for &v in &rows {
        d = (d * 131 + v + 1) % 1000000007
    }
    println!("json_records={},{},{}", rows[0], rows.len(), d);
}
