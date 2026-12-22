"""Print matched NEON/scalar time ratios and one-sided bootstrap bounds."""
import math
import random
import statistics
import sys
from collections import defaultdict
from pathlib import Path


def quantile(values, p):
    ordered = sorted(values)
    at = (len(ordered) - 1) * p
    low = math.floor(at)
    return ordered[low] + (at - low) * (ordered[math.ceil(at)] - ordered[low])


def ratio(rows, p):
    return quantile([n for _, n in rows], p) / quantile([s for s, _ in rows], p)


sizes = defaultdict(lambda: defaultdict(list))
for path in map(Path, sys.argv[1:]):
    for line in path.read_text().splitlines():
        if not line.startswith("pair, "):
            continue
        _, size, pair, order, scalar_time, neon_time = line.split(", ")
        group = sizes[int(size)][path.name]
        assert int(pair) == len(group) and int(scalar_time) > 0 and int(neon_time) > 0
        group.append((int(scalar_time), int(neon_time)))

assert set(sizes) == {64, 4096, 4099}
for size, sessions in sorted(sizes.items()):
    groups = list(sessions.values())
    assert len(groups) == 3 and all(len(group) == 12 for group in groups)
    rows = sum(groups, [])
    rng = random.Random(39871)
    boot = [[], []]
    for repeat in range(5000):
        sample = []
        for group in rng.choices(groups, k=len(groups)):
            sample.extend(rng.choices(group, k=len(group)))
        for results, p in zip(boot, (0.5, 0.95)):
            results.append(ratio(sample, p))
    print(size, len(rows), round(statistics.median([s for s, _ in rows])),
          round(statistics.median([n for _, n in rows])),
          *(f"{v:.3f}" for b, p in zip(boot, (0.5, 0.95))
            for v in (ratio(rows, p), quantile(b, 0.95))))
