#!/usr/bin/env python3
"""Independent exact checks for the signed Bala extension."""

from functools import cache
from math import comb


@cache
def zchoose(a, b):
    """Compute the signed falling-product value with integer arithmetic."""
    if a >= 0:
        return comb(a, b)
    sign = 1 if b % 2 == 0 else -1
    return sign * comb(b - a - 1, b)


def scaled(a, b, n):
    return zchoose(a * n, b * n)


def cubic(a, b):
    return a * b * (a - b)


def bala(m, k, n):
    return scaled(m + 2, k + 1, n) - zchoose(m, k) * scaled(m + 2, 1, n)


def exact_signed_cross(p, r, a, b):
    """Before reduction, test the signed binomial/unit-products identity."""
    assert a < 0
    q = p**r
    n = q // p
    c = b - a
    assert cubic(a, b) == cubic(c, b)
    products = [1]
    for j in range(c):
        block = 1
        for i in range(1, q):
            if i % p:
                block *= j * q + i
        products.append(products[-1] * block)
    for scale in (q, n):
        assert c * scaled(a, b, scale) == (-1)**b * (-a) * scaled(c, b, scale)
    assert scaled(a, b, q) * products[b] * products[c - b] == scaled(a, b, n) * products[c]


def stronger_blocks(p, r, tops):
    """Check all terms at the sharper paper-only modulus."""
    q = p**r
    h = 5 * r - int(p == 5)
    mod = p**h
    units = [i for i in range(1, q) if i % p]
    inverses = [pow(i, -1, mod) for i in units]
    d_values = [pow(i * (q - i), -1, mod) for i in units]
    s = sum(d_values) % mod
    v = sum(d*d for d in d_values) % mod
    t = q*q*s % mod
    c = t * pow(2, -1, mod) % mod
    assert s % q == 0
    assert v % p**(r - int(p == 5)) == 0
    assert t*t % mod == 0
    for a in tops:
        prod = 1
        for i_inv in inverses:
            prod = prod * (1 + a*q*i_inv) % mod
        assert prod == (1 + a*(a+1)*c) % mod
    return c, mod


def check():
    transport_cases = 0
    for p in (5, 7, 11):
        for r in (1, 2):
            for depth in (1, 2):
                for b in (0, 1, 2, 3, 6):
                    c = p**depth * (1 + b // (p**depth))
                    a = b - c
                    exact_signed_cross(p, r, a, b)
                    transport_cases += 1
    print(f"Exact signed cross-products with p | B−A: {transport_cases} cases")

    block_cases = 0
    scaled_cases = 0
    bala_cases = 0
    for p, max_r in ((5, 4), (7, 3), (11, 3), (13, 2), (19, 2)):
        for r in range(1, max_r + 1):
            tops = range(-2*p-1, 2*p+2)
            c, mod = stronger_blocks(p, r, tops)
            block_cases += len(tops)
            q = p**r
            target = p**(3*r+3) if r >= 2 else mod
            for a in (-p-1, -p, 1-p, -3, -2, -1, 0, 1, 2, 3, p-1, p):
                bs = sorted({0, 1, 2, 3, max(0, a-1), max(0, a), max(0, a+1)})
                for b in bs:
                    lhs = scaled(a, b, q)
                    prev = scaled(a, b, q//p)
                    assert (lhs - prev * (1+c*cubic(a, b))) % mod == 0
                    assert (prev - zchoose(a, b)) % p**3 == 0
                    scaled_cases += 1
                for k in bs:
                    assert (bala(a - 2, k, q) - bala(a - 2, k, q//p)) % target == 0
                    bala_cases += 1
    print(f"Stronger paper-only block expansion: {block_cases} cases with negative and nonnegative block indices")
    print(f"Signed scaled-binomial expansion: {scaled_cases} cases")
    print(f"Bala congruence and sharper first step: {bala_cases} cases")
    print("All exact checks passed.")


if __name__ == "__main__":
    check()
