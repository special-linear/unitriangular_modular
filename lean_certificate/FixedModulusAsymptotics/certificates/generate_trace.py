"""Regenerate the norm and grid certificates for the weighted trace bounds.

Only the last pair of rounded solves is needed for each initial norm.
Rows of the norm certificate are ordered by size and then lexicographically by permutation.
The grid rows are t, w and f in units of 10^-14. Lean checks the inequalities
on the proposed values, independently of the search and rounding here.
"""

from pathlib import Path
from itertools import permutations
from math import isqrt

ROOT = Path(__file__).resolve().parent
# m, z in units of 10^-5, y in units of 10^-3, threshold in
# hundredths, numerator and denominator of the ratio, tail cutoff.
params = [
    (2, 51587, 6, 210, 299, 300, 500),
    (5, 49315, 25, 205, 976, 1000, 85),
    (6, 47522, 40, 205, 972, 1000, 85),
    (7, 45634, 55, 205, 966, 1000, 85),
    (8, 44048, 67, 205, 954, 1000, 85),
    (9, 42939, 75, 205, 945, 1000, 85),
    (10, 41939, 82, 210, 950, 1000, 85),
]


def mat(n, Z, Y):
    """Integer-scaled independence polynomial on permutations of size n."""
    P = list(permutations(range(n)))
    index = {p: i for i, p in enumerate(P)}
    rows = [{} for _ in P]
    cols = [{} for _ in P]
    scale = 100000 ** (n // 2)
    for mask in range(1 << (n - 1)):
        if mask & (mask << 1):
            continue
        L = [j for j in range(n - 1) if mask >> j & 1]
        fac = scale // ((-100000) ** len(L))
        for i, p in enumerate(P):
            w = fac
            a = list(p)
            for k in L:
                if p[k] < p[k + 1]:
                    a[k], a[k + 1] = a[k + 1], a[k]
                    w *= Z
                else:
                    w *= 100 * Y
            j = index[tuple(a)]
            rows[i][j] = rows[i].get(j, 0) + w
    di = [e.pop(i) for i, e in enumerate(rows)]
    assert min(di) > 0
    for i, e in enumerate(rows):
        for j, c in e.items():
            assert i < j
            cols[j][i] = c
    return scale, di, [list(d.items()) for d in rows], [list(d.items()) for d in cols]


def seed(n, Z, Y, output):
    """Generate the witness vectors by alternating triangular solves."""
    scale, di, R, S = mat(n, Z, Y)
    N = len(di)

    def up(b, M, J):
        a = [0] * N
        for i in J:
            u = b[i] * scale
            for j, h in M[i]:
                u -= h * a[j]
            a[i] = -((-u) // di[i])
        return a

    b = [10**15] * N
    for rep in range(25):
        a = up(b, R, range(N - 1, -1, -1))
        v = up(a, S, range(N))
        assert min(v) > 0
        if rep != 24:
            h = max(v)
            b = [1 + x * 10**15 // h for x in v]
    for x, y in zip(a, v):
        print(x, y, file=output)
    return 1 + isqrt(max(x * 10**16 // y for x, y in zip(v, b)))  # grid 1e-8


G = 10**14


def div(x, y):
    assert y > 0
    return (x + y - 1) // y


def mul(x, y):
    return div(x * y, G)


def ratio(x, y):
    return div(x * G, y)


def first(lo, hi, ok):
    assert ok(hi)
    while hi - lo > 1:
        u = (lo + hi) // 2
        if ok(u):
            hi = u
        else:
            lo = u
    return hi


def scalar(par, seed):
    """Construct the grid and check the constant tail continuation."""
    m, Z, Y, H, rn, rd, L = par
    B = H * (G // 100)
    C = ratio(G, G - Y * B // 1000)
    z = Z * (G // 100000)
    s = mul(z, mul(C, C))
    r = ratio(rn, rd)
    R2 = mul(r, r)
    w = [0]
    t = [G]
    f = [G - Y * B // 1000]
    power = [G]
    g = [0]

    def trial(n, T, tail=False):
        """Check the proposed price using the scalar recurrence."""
        q = 0
        h = ratio(s, rn * max(1, T) // rd)
        for i in range(n):
            if tail and i == L:
                if q * G * rn * (rd - rn) > t[L] ** 2 * rd**2:
                    return False
                q = Q
            u = min(i, L)
            V = mul(
                mul(f[u], f[u]),
                mul(R2, q) + mul(t[min(n - 1 - i, L)], t[min(n - 1 - i, L)]),
            )
            a = mul(h, t[u])
            den = G - mul(mul(a, a), V)
            if den <= 0:
                return False
            q = ratio(V, den)
        return True

    zcr = div(mul(z, C) * rd, rn)
    for n in range(1, L + 1):
        power.append(mul(power[-1], r))
        if n <= 8:
            T = seed[n - 1] * (G // 10**8)
            for _ in range(n):
                T = mul(T, zcr)
        else:
            T = first(0, t[-1] * 3, lambda h: trial(n, h))
        t.append(T)
        g.append(mul(mul(power[n], T), mul(power[n], T)))

        def star(x):
            return G + sum(div(g[j] * G, 4 * (x - w[j])) for j in range(1, n)) <= x

        w.append(first(w[-1], B * G // C, star))
        f.append(ratio(f[0], G - div(Y * mul(C, w[-1]), 1000)))
    f[L] = G
    assert mul(s, t[L]) * rd**2 <= G * rn * (rd - rn)
    assert mul(C, w[L] + div(mul(power[L], t[L]) * rd, 2 * (rd - rn))) <= B
    Q = div(t[L] ** 2 * rd**2, G * rn * (rd - rn))
    for n in range(L + 1, 2 * L):
        assert trial(n, t[L])
    assert trial(2 * L, t[L], True)
    with (ROOT / f"W9-{m}.txt").open("w", encoding="ascii", newline="\n") as out:
        for row in zip(t, w, f):
            print(*row, file=out)
    print(m, L, t[L], w[L], flush=True)


def main():
    for par in params:
        m, Z, Y, *rest = par
        with (ROOT / f"W8-{m}.txt").open("w", encoding="ascii", newline="\n") as out:
            nums = [seed(n, Z, Y, out) for n in range(1, 9)]
        print("W8", m, *nums, flush=True)
        scalar(par, nums)


if __name__ == "__main__":
    main()
