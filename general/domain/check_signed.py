"""Exact regression checks of the signed Bala family and its block reduction."""

from collections import Counter
from functools import lru_cache
from math import comb

CASES = ((5, 2), (5, 3), (7, 2), (7, 3), (11, 2), (13, 2), (5, 4))
TOP = range(-8, 13)
LOWER = range(1, 13)


@lru_cache(maxsize=None)
def choose(top, lower):
    if top >= 0:
        return comb(top, lower)
    sign = -1 if lower % 2 else 1
    return sign * comb(lower - top - 1, lower)


def value(m, k, n):
    a, b = m + 2, k + 1
    return choose(a * n, b * n) - choose(m, k) * choose(a * n, n)


def run(p, r):
    q = p**r
    n = q // p
    precision = p ** (3 * r + 3)
    units = [i for i in range(1, q) if i % p]
    fibers = Counter(i % p for i in units)
    assert fibers == {i: p ** (r - 1) for i in range(1, p)}
    d = [pow(i * (q - i), -1, precision) for i in units]
    assert sum(d) % q == 0
    assert sum(x*x for x in d) % p == 0
    if (p, r) == (5, 2):
        assert all(x*x % p == 1 for x in d)
    correction = q*q*sum(d) % precision
    assert correction*p**3 % precision == 0
    assert correction**2 % precision == 0

    def normalized_block(t):
        current = 1
        for i in units:
            current = current * (1 + t*q*pow(i, -1, precision)) % precision
        return current

    for t in [*range(-25, 26), -q-1, q+1]:
        expected = 1 + t*(t+1)//2*correction
        assert (normalized_block(t) - expected) % precision == 0

    counts = Counter()
    for m in TOP:
        for k in LOWER:
            a, b = m+2, k+1
            assert b*(a-b)*choose(a,b) == a*(a-1)*choose(m,k)
            for bottom in [1, b]:
                before = choose(a*n, bottom*n)
                after = choose(a*q, bottom*q)
                weight = a*bottom*(a-bottom)
                assert weight % 2 == 0
                assert (after - before*(1 + weight//2*correction)) % precision == 0
                assert (before - choose(a, bottom)) % p**3 == 0
                if a < 0:
                    for level in [n, q]:
                        assert (bottom-a)*choose(a*level, bottom*level) == (
                            (-1)**(bottom*level) * (-a) *
                            choose((bottom-a)*level, bottom*level)
                        )
            diff = value(m,k,q) - value(m,k,n)
            assert diff % precision == 0
            counts["signed upper" if a < 0 else "nonnegative upper"] += 1
            counts["sharp"] += diff % (p*precision) != 0
            counts["zero adjacent difference"] += diff == 0
    choose.cache_clear()
    print(f"p={p}, r={r}: {dict(counts)}, boundary blocks verified")


if __name__ == "__main__":
    for case in CASES:
        run(*case)

    for p, r, remainder in [(3, 2, 13122), (5, 1, 13125)]:
        difference = value(2, 1, p**r) - value(2, 1, p ** (r - 1))
        assert difference % p**(3*r+3) == remainder
        print(f"Out-of-domain p={p}, r={r}: remainder {remainder} modulo p^(3r+3)")
