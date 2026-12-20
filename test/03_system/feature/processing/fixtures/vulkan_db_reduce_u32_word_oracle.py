"""Offline paired-word workgroup model checked against scalar Python integers."""

from random import Random

LANES = 128
MASK = (1 << 32) - 1
EMPTY = (0, 0, 0, MASK, 0)


def merge(a, b):
    ac, al, ah, amin, amax = a
    bc, bl, bh, bmin, bmax = b
    low = (al + bl) & MASK
    return ac + bc, low, ah + bh + int(low < al), min(amin, bmin), max(amax, bmax)


def group_reduce(states):
    for step in (64, 32, 16, 8, 4, 2, 1):
        for lane in range(step):
            states[lane] = merge(states[lane], states[lane + step])
    return states[0]


def hierarchical(values, present):
    rows = len(values)
    if rows == 0:
        return EMPTY
    values_words = list(values)
    masks = [0] * ((rows + 31) // 32)
    for row, valid in enumerate(present):
        if valid:
            masks[row // 32] |= 1 << (row % 32)

    partials = []
    for base in range(0, rows, LANES):
        states = [EMPTY] * LANES
        for lane in range(min(LANES, rows - base)):
            row = base + lane
            if masks[row // 32] & (1 << (row % 32)):
                value = values_words[row]
                states[lane] = (1, value, 0, value, value)
        partials.append(group_reduce(states))

    states = [EMPTY] * LANES
    for lane in range(LANES):
        for group in range(lane, len(partials), LANES):
            states[lane] = merge(states[lane], partials[group])
    return group_reduce(states)


def oracle(values, present):
    included = [value for value, valid in zip(values, present) if valid]
    if not included:
        return EMPTY
    total = sum(included)
    return len(included), total & MASK, total >> 32, min(included), max(included)


rng = Random(70)
cases = [
    ([], []),
    ([MASK], [True]),
    ([0], [True]),
    ([MASK] * 65536, [True] * 65536),
    ([MASK] * 513, [False] * 513),
    ([MASK, MASK, 0, 7, MASK], [True, True, True, True, False]),
]
for n in (31, 32, 33, 127, 128, 129, 255, 256, 257, 16384, 16385, 65535, 65536):
    present = [rng.randrange(5) < 2 for _ in range(n)]
    values = [rng.getrandbits(32) if valid else MASK for valid in present]
    cases.append((values, present))
for values, present in cases:
    assert hierarchical(values, present) == oracle(values, present), len(values)
print(f"PASS paired-U32 Vulkan summary hierarchy matches independent integer oracle in {len(cases)} cases")
