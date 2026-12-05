struct Item { id: i64, name: String, val: i64, ok: bool }

fn skip_ws(b: &[u8], mut p: usize) -> usize {
    while p < b.len() && matches!(b[p], b' ' | b'\n' | b'\r' | b'\t') { p += 1; }
    p
}
fn parse_str(b: &[u8], mut p: usize) -> (String, usize) {
    p += 1;
    let start = p;
    while p < b.len() && b[p] != b'"' { p += 1; }
    (String::from_utf8_lossy(&b[start..p]).into_owned(), p + 1)
}
fn parse_int(b: &[u8], mut p: usize) -> (i64, usize) {
    let start = p;
    if p < b.len() && b[p] == b'-' { p += 1; }
    while p < b.len() && b[p].is_ascii_digit() { p += 1; }
    let v = std::str::from_utf8(&b[start..p]).unwrap().parse::<i64>().unwrap();
    (v, p)
}
fn parse_items(src: &str) -> Vec<Item> {
    let b = src.as_bytes();
    let mut p = skip_ws(b, 0) + 1;
    let mut out = Vec::with_capacity(100);
    loop {
        p = skip_ws(b, p);
        if b[p] == b']' { break; }
        p = skip_ws(b, p + 1);
        let mut it = Item { id: 0, name: String::new(), val: 0, ok: false };
        loop {
            p = skip_ws(b, p);
            if b[p] == b'}' { p += 1; break; }
            let (k, np) = parse_str(b, p);
            p = skip_ws(b, np);
            p = skip_ws(b, p + 1);
            match k.as_str() {
                "id" => { let (v, n2) = parse_int(b, p); it.id = v; p = n2; }
                "val" => { let (v, n2) = parse_int(b, p); it.val = v; p = n2; }
                "name" => { let (v, n2) = parse_str(b, p); it.name = v; p = n2; }
                _ => {
                    if b[p..].starts_with(b"true") { it.ok = true; p += 4; }
                    else { it.ok = false; p += 5; }
                }
            }
            p = skip_ws(b, p);
            if b[p] == b',' { p += 1; }
        }
        out.push(it);
        p = skip_ws(b, p);
        if b[p] == b',' { p += 1; }
    }
    out
}
fn main() {
    let mut payload = String::from("[");
    for i in 0..100i64 {
        if i > 0 { payload.push(','); }
        payload.push_str(&format!("{{\"id\":{},\"name\":\"item_{}\",\"val\":{},\"ok\":{}}}", i, i, (i * 37 + 13) % 1000, i % 2 == 0));
    }
    payload.push(']');
    let mut total_bytes: i64 = 0;
    let mut sum_vals: i64 = 0;
    for _ in 0..20 {
        let items = parse_items(&payload);
        let mut out = String::from("[");
        for (idx, it) in items.iter().enumerate() {
            sum_vals += it.id + it.val;
            if idx > 0 { out.push(','); }
            out.push_str(&format!("{{\"id\":{},\"name\":\"{}\",\"val\":{},\"ok\":{}}}", it.id, it.name, it.val, it.ok));
        }
        out.push(']');
        total_bytes += out.len() as i64;
    }
    println!("json_chk={},{}", total_bytes, sum_vals);
}
