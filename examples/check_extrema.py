"""Finite checks for Section 4. Run with Python 3.9 or later, without -O."""

from bisect import bisect_left
from fractions import Fraction
from math import gcd, isqrt, prod


def coefficients(limit):
    # Enumerate the actual roots, independently of the local factorization.
    squarefree = [True] * (limit + 1)
    for a in range(2, isqrt(limit) + 1):
        for j in range(a * a, limit + 1, a * a):
            squarefree[j] = False
    counts = [None]
    leading, following, third = [], [], []
    tested = 0
    for m in range(1, limit + 1):
        rho = [0] * m
        for x in range(m):
            rho[x * x % m] += 1
        counts.append(rho)
        for b, r in enumerate(rho):
            d = gcd(m, b)
            if not r or not squarefree[d]:
                continue
            tested += 1
            q, a = m // d, b // d
            if d > 1:
                assert gcd(q, d) == 1
                n0 = -a * pow(q, -1, d) % d
                value, rem = divmod(a + q * n0, d)
                assert rem == 0 and gcd(q, value) == 1
                assert r == counts[q][value % q]
                assert 3 * r**2 <= 4 * m
            assert r**6 < 128**6 * q
            if 3 * r**2 == 8 * m:
                leading.append((m, b))
            elif 15 * r**2 == 32 * m:
                following.append((m, b))
            else:
                assert r**2 <= 2 * m
                if r**2 == 2 * m:
                    third.append((m, b))
    assert leading == [(24, 1)]
    assert following == [(120, 1), (120, 49)]
    assert third == [(8, 1)]
    print(f"{tested} reduced pairs with roots, 1 <= m <= {limit}.")
    print("Top three values of rho^2/m: 8/3, 32/15, 2.")


def thresholds():
    primes = [p for p in range(2, 64) if all(p % a for a in range(2, isqrt(p) + 1))]
    assert len(primes) == 18 and prod(primes) == 117288381359406970983270
    assert (2 ** (1 + len(primes))) ** 6 < 128**6 * prod(primes)
    assert (Fraction(13, 8) + Fraction(3, 2**30)) ** 2 < Fraction(8, 3)
    assert Fraction(32, 15) < Fraction(3, 2) ** 2
    assert (128 * 8) ** 6 == 2**60 and (128 * 32) ** 6 == 2**72
    cut = Fraction(29, 20)
    assert (cut + Fraction(6, 2**36)) ** 2 < Fraction(32, 15)
    assert (cut - Fraction(1, 32)) ** 2 > 2
    assert 9 * Fraction(1, 4) == 2 + Fraction(1, 3) * Fraction(3, 4)
    print("Numerical inequalities at both thresholds and in the degree criterion checked.")


def windows():
    positions = {}
    tests = 0
    for m, c, period, expected in (
        (24, 1, 6, [1, 5]),
        (120, 1, 30, [1, 11, 19, 29]),
        (120, 49, 30, [7, 13, 17, 23]),
    ):
        roots = [x for x in range(1, 6000) if (x * x - c) % m == 0]
        t = len(expected)
        assert roots[:t] == expected
        assert all(y - x == period for x, y in zip(roots, roots[t:]))
        h = positions[m, c] = [(x * x - c) // m for x in roots]
        assert h[:2] == [0, 1] and h[t + 1] <= 15
        if m == 120:
            # On H_k < N <= H_{k+1} it suffices to check the two endpoints.
            for k, (left, right) in enumerate(zip(h, h[1:])):
                assert 15 * k**2 < 32 * (left + 1)
                assert 32 * right <= 15 * (k + 2) ** 2
        for k in range(225, 501):
            assert min(h[i + k] - h[i] for i in range(2, len(h) - k)) >= h[k + 1]
            # Check transitions, the middle of each plateau and both adjacent shifts.
            for n in {h[k] + 1, (h[k] + h[k + 1]) // 2, h[k + 1] - 1, h[k + 1]}:
                lo = h[k] - n + 1
                for r in (lo - 1, lo, 0, 1, 2, h[2], h[t + 1]):
                    count = bisect_left(h, r + n) - bisect_left(h, r)
                    optimal = lo <= r <= 0 or (r == 1 and n == h[k + 1])
                    assert count <= k + 1 and (count == k + 1) == optimal
                    tests += 1
    a, b = positions[120, 1], positions[120, 49]
    for s in range(1, 190):
        i = 4 * s
        assert b[i] - a[i] == 3 * s and a[i + 2] - b[i + 2] == s + 1
    for s in range(3, 190):
        n = (15*s*s + s)//2 + 1
        assert n == a[4*s] + 1
        q, u = (bisect_left(h, n) for h in (positions[24, 1], a))
        assert u == 4*s + 1 and 4*q*q < 5*u*u
    print("The endpoint is exceeded at the jumps of 1 + 120n for 3 <= s < 190.")
    assert bisect_left(a, 21) == bisect_left(b, 21) == bisect_left(positions[24, 1], 21) == 7
    print(f"{tests} window checks, 225 <= k <= 500. The two identities for the jump lengths hold.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are active.")
    coefficients(1500)
    thresholds()
    windows()
