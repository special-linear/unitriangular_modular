"""Reproduce the finite path witnesses using Python 3 and NumPy.

Only the checker in Certificate.lean is trusted with the mathematical conditions.
The files contain a flat list of natural numbers in the order used by its readers.
"""

from collections import deque
from itertools import permutations
from pathlib import Path

import numpy as np


CASES = [(10,'B',6,[1,3],1,6),(11,'A',5,[1],5,12),(12,'B',6,[1,5],3,20),
 (13,'A',6,[1],2,5),(14,'B',7,[1,3,5],2,21),(15,'B',8,[1,2,4,7],2,25),
 (16,'B',8,[1,3,5,7],3,44),(17,'A',8,[1],4,11),(19,'C',9,[1],2,7),
 (23,'C',11,[1],1,4)]


def schedules(m, lists, cap):
    """Breadth-first search with explicit instructions, least significant digit first."""
    def mag(x):
        return min(x % m, -x % m)

    d = len(lists)
    D = np.full((m//2 + 1, d, d), 80, int)
    code = np.zeros_like(D)
    for i, S in enumerate(lists):
        for j, T in enumerate(lists):
            start = (0, 0, 0)
            queue = deque([start])
            paths = {start: ()}
            while queue:
                st = queue.popleft()
                x, l, r = st
                path = paths[st]
                cost = len(path) - l - r
                if r == len(T) and D[mag(x), i, j] > cost:
                    D[mag(x), i, j] = cost
                    code[mag(x), i, j] = sum(v * 5**p for p, v in enumerate(path))
                if cost == cap or len(T) - r > cap - cost:
                    continue
                for tap in range(l, len(S)):
                    for eps in (-1, 1):
                        z = (x + eps*S[tap]) % m
                        mark = r < len(T) and mag(z) == T[r]
                        nxt = (z, tap, r + mark)
                        if nxt not in paths:
                            paths[nxt] = (path + (3,)*(tap-l) + (1 if eps == 1 else 2,)
                                          + (4,)*mark)
                            queue.append(nxt)
    return D, code


def frontier(T, a, b):
    """Fold the path potential into the profile. Keep only undominated bounds."""
    _, u, d, _ = T.shape
    rows = [np.zeros((u, d), int)]
    if u == 1:
        # Bit sets index profiles above and below each possible component.
        active = 1
        high, low = {}, {}
        def index(i, g):
            bit = 1 << i
            for j, x in enumerate(g[0].tolist()):
                for y in range(-20, x + 1):
                    high[j, y] = high.get((j, y), 0) | bit
                for y in range(x, 70):
                    low[j, y] = low.get((j, y), 0) | bit
        index(0, rows[0])
        for i, f in enumerate(rows):
            if not (active >> i) & 1:
                continue
            for g in (T + f[:, None, :]).min(axis=3) - b:
                above = below = active
                for j, x in enumerate(g[0].tolist()):
                    above &= high.get((j, max(-20, x)), 0)
                    below &= low.get((j, x), 0)
                    if not above and not below:
                        break
                if above:
                    continue
                active &= ~below
                active |= 1 << len(rows)
                index(len(rows), g)
                rows.append(g)
        rows = [f for i, f in enumerate(rows) if (active >> i) & 1]
    else:
        def covers(f, g):
            return sum((g-f).max(axis=1)) <= 0
        while True:
            added = False
            for f in rows.copy():
                for g in (T + f[:, None, :]).min(axis=3):
                    g[0] -= b
                    if any(covers(h, g) for h in rows):
                        continue
                    shift = g.min(axis=1)
                    g -= shift[:, None]
                    g[0] += shift.sum()
                    rows = [h for h in rows if not covers(g, h)]
                    rows.append(g)
                    added = True
            if not added:
                break
    return np.array(rows) + 32


def generate(m, family, cap, units, a, b):
    h = m // 2
    lists = [s for k in range(1, 4 if family == 'B' else 3)
             for s in permutations(range(1, h+1), k) if family == 'A' or s[0] == 1]
    D, code = schedules(m, lists, cap)
    T = a*np.array([D[[min(x*u % m, -x*u % m) for u in units]] for x in range(h+1)])
    F = frontier(T, a, b)
    assert F.min() >= 0 and F.max() < 100
    lines = []
    def emit(values):
        lines.append(' '.join(str(v) for v in values))
    emit(units)
    emit(pow(u, -1, m) for u in units)
    emit(sum(v * 32**j for j, v in enumerate(S)) for S in lists)
    for block in (16*code + np.minimum(15, D)):
        for row in block:
            emit(row)
    for f in F:
        emit(f.flat)
    # The correction charges on each edge sum to at most b.
    for f in F:
        row = []
        for g in (T + f[:, None, :]).min(axis=3):
            good = np.ones(len(F), bool)
            if len(units) == 1:
                for j, x in enumerate(g[0]):
                    good &= F[:, 0, j] >= x - b
                    if good.sum() <= 8:
                        break
            for k in np.flatnonzero(good):
                delta = (g - F[k]).max(axis=1)
                if delta.sum() <= b:
                    assert delta.min() >= -100
                    row.extend([k, *(delta+100)])
                    break
            else:
                raise ValueError('uncovered edge')
        emit(row)
    Path(__file__).with_name(f'U{m}.txt').write_text('\n'.join(lines)+'\n', encoding='ascii')
    print(m, a, b, len(units), len(lists), len(F), flush=True)


if __name__ == '__main__':
    for args in CASES:
        generate(*args)
