def make_tree(d):
    if d <= 0:
        return (None, None)
    return (make_tree(d - 1), make_tree(d - 1))

def item_check(n):
    l, r = n
    return 1 if l is None else 1 + item_check(l) + item_check(r)

min_d, max_d = 4, 12
total = item_check(make_tree(max_d + 1))
ll = make_tree(max_d)
for d in range(min_d, max_d + 1, 2):
    iters = 1 << (max_d - d + min_d)
    chk = 0
    for _ in range(iters):
        chk += item_check(make_tree(d))
    total += chk
total += item_check(ll)
print(f"binary_trees={total}")
