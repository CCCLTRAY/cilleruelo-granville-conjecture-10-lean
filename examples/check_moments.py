"""Exact finite checks for the translated windows in the combined manuscript.

Enumerate all words for six primes. The comparison epsilon = (2r+1)/(2n)
uses integer powers, so no floating point tolerance is needed. Python 3.8+ and the standard library suffice.
"""
from collections import Counter
from itertools import product
from math import comb, gcd, isqrt, prod


def is_prime(q):
    return q >= 2 and all(q % a != 0 for a in range(2, isqrt(q) + 1))


def check(primes, d, r):
    n = len(primes)
    modulus = prod(primes)
    weights = [modulus // p for p in primes]
    total = sum(weights)
    assert gcd(total, modulus) == 1 and d < min(primes)
    v, u = 2*n, 2*r+1
    bound = modulus**(v-u)
    data = []
    for word in product(range(d), repeat=n):
        moments = tuple(sum(a*comb(i, j) for i, a in enumerate(word))
                        for j in range(r))
        y = sum(a*w for a, w in zip(word, weights))
        # Each translated root y - y0 solves prod(X + y0 - j*total) = 0.
        assert prod(y - j*total for j in range(d)) % modulus == 0
        data.append((y % modulus, moments))
    data.sort()
    assert len(set(y for y, _ in data)) == d**n
    # Check all classes, and separate adjacent classes including the wrap.
    sizes = Counter(m for _, m in data)
    i = 0
    while i < len(data):
        y, m = data[i]
        j = i + sizes[m]
        assert j <= len(data) and all(k == m for _, k in data[i:j])
        last = data[j-1][0]
        end = data[j][0] if j < len(data) else data[0][0] + modulus
        assert (last-y)**v < bound <= (end-last)**v
        i = j

    # Independently count the largest circular window by a sliding pointer.
    values = [y for y, _ in data]
    circle = values + [y + modulus for y in values]
    best = right = 0
    for left, y in enumerate(values):
        while right < len(circle) and (circle[right]-y)**v < bound:
            right += 1
        best = max(best, right-left)
    assert best == max(sizes.values())
    print(f"d={d} r={r} epsilon={u}/{v} words={len(data)} "
          f"classes={len(sizes)} largest={best}")


if __name__ == "__main__":
    primes = [1_000_061_577_181 + 30*i for i in range(6)]
    assert all(is_prime(p) for p in primes)
    for d in (2, 3, 4):
        for r in (0, 1, 2):
            check(primes, d, r)
