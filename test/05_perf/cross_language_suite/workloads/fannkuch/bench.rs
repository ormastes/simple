fn main() {
    const N: usize = 9;
    let mut perm = [0usize; N];
    let mut perm1 = [0usize; N];
    let mut count = [0usize; N];
    for i in 0..N { perm1[i] = i; }
    let mut max_flips: i64 = 0;
    let mut checksum: i64 = 0;
    let mut perm_count: i64 = 0;
    let mut r = N;
    loop {
        while r != 1 { count[r - 1] = r; r -= 1; }
        perm.copy_from_slice(&perm1);
        let mut flips: i64 = 0;
        while perm[0] != 0 {
            let p0 = perm[0];
            let half = (p0 + 1) / 2;
            for lo in 0..half {
                let hi = p0 - lo;
                perm.swap(lo, hi);
            }
            flips += 1;
        }
        if flips > max_flips { max_flips = flips; }
        checksum += if perm_count % 2 == 0 { flips } else { -flips };
        perm_count += 1;
        loop {
            if r == N {
                println!("fannkuch={},{}", checksum, max_flips);
                return;
            }
            let p0 = perm1[0];
            for j in 0..r { perm1[j] = perm1[j + 1]; }
            perm1[r] = p0;
            count[r] -= 1;
            if count[r] > 0 { break; }
            r += 1;
        }
    }
}
