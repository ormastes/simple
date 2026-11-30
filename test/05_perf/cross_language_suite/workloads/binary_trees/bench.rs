struct Node { l: Option<Box<Node>>, r: Option<Box<Node>> }
fn make_tree(d: i32) -> Box<Node> {
    if d <= 0 { Box::new(Node { l: None, r: None }) }
    else { Box::new(Node { l: Some(make_tree(d - 1)), r: Some(make_tree(d - 1)) }) }
}
fn item_check(n: &Node) -> i64 {
    match (&n.l, &n.r) {
        (Some(l), Some(r)) => 1 + item_check(l) + item_check(r),
        _ => 1,
    }
}
fn main() {
    let min_d = 4; let max_d = 12;
    let mut total = item_check(&make_tree(max_d + 1));
    let ll = make_tree(max_d);
    let mut d = min_d;
    while d <= max_d {
        let iters = 1 << (max_d - d + min_d);
        let mut chk = 0;
        for _ in 0..iters { chk += item_check(&make_tree(d)); }
        total += chk;
        d += 2;
    }
    total += item_check(&ll);
    println!("binary_trees={}", total);
}
