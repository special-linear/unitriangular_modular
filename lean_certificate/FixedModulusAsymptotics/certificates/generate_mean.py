"""Reproduce the two radix-19 witnesses with Python 3 and NumPy.

The local cost search uses generate.py. Lean independently checks the tap
programs, rotated transitions and twelfth increment.
"""

from itertools import permutations
from pathlib import Path

import numpy as np

from generate import schedules

ROOT = Path(__file__).parent
LEVELS = [(i,) for i in range(1, 10)] + list(permutations(range(1, 10), 2))
POS = {s: i for i, s in enumerate(LEVELS)}


def mag(i):
    return min(i % 19, -i % 19)


def states(d, rotations):
    ids = {bytes(81): 0}
    profiles = [bytes(81)]
    arcs = []
    for row in profiles:
        cost = (d + np.frombuffer(row, dtype=np.uint8)).min(axis=2)
        price = cost.min(axis=1)
        cost -= price[:, None]
        assert cost.max() <= 8
        edges = []
        for n, candidates in zip(price, cost[:, rotations]):
            key, rotation = min((v.tobytes(), k) for k, v in enumerate(candidates))
            if key not in ids:
                ids[key] = len(profiles)
                profiles.append(key)
            edges.append((ids[key], rotation, int(n)))
        arcs.append(edges)
    return np.frombuffer(b"".join(profiles), dtype=np.uint8).reshape(-1, 81), np.array(
        arcs
    )


def main():
    rotations = np.array(
        [[POS[tuple(mag(u * i) for i in s)] for s in LEVELS] for u in range(1, 10)]
    )
    inverse = rotations[[mag(pow(u, -1, 19)) - 1 for u in range(1, 10)]]
    d, instructions = schedules(19, LEVELS, 9)
    d = d.astype(np.uint8)
    profiles, arcs = states(d, rotations)
    assert profiles.shape == (66662, 81)
    targets, units, prices = arcs.transpose(2, 0, 1)
    w = np.zeros(len(profiles), dtype=np.int64)
    for k in range(12):
        y = w[targets] + 19**k * prices
        values = y[:, 0] + 2 * y[:, 1:].sum(axis=1)
        inc = int((values - 19 * w).max())
        print(k + 1, inc, flush=True)
        w = values
    assert inc == 5157905671760816
    # Sorting by local cost only speeds up the verified existential search.
    # Unavailable local paths have cost 80.
    rows = np.argsort(d.astype(float) + profiles.mean(axis=0), axis=2)
    costs = np.take_along_axis(d, rows, axis=2)
    ranked = rows + 81 * costs.astype(np.int64)
    programs = 16 * instructions + np.minimum(d, 15)
    data = [
        np.array([sum(v * 32**i for i, v in enumerate(s)) for s in LEVELS]),
        rotations,
        inverse,
        programs,
        ranked,
    ]
    with (ROOT / "P5-local.txt").open("w", encoding="ascii", newline="\n") as out:
        for a in data:
            for row in a.reshape(-1, 81):
                out.write(" ".join(str(int(v)) for v in row) + "\n")
    # Each ASCII line contains 41 pairs of base-nine profile entries
    # followed by ten four-character base-90 transition codes. The
    # successor uses the inverse of the normalizing permutation.
    padded = np.pad(profiles, ((0, 0), (0, 1)))
    codes = 100 * targets + 10 * inverse[units, 0] + prices
    # For LEVELS[0] = (1,), this inverse image is the new multiplier minus one.
    assert prices.max() < 10 and codes.max() < 90**4
    raw = np.empty((len(profiles), 82), dtype=np.uint8)
    raw[:, :41] = 33 + padded[:, ::2] + 9 * padded[:, 1::2]
    for k in range(4):
        raw[:, 41 + k : 81 : 4] = 33 + codes // 90**k % 90
    raw[:, -1] = 10
    (ROOT / "P5-states.txt").write_bytes(raw.tobytes())


if __name__ == "__main__":
    main()
