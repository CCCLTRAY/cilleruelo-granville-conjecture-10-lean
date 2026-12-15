"""Finite exact checks for Cyclotomic Polynomials, Equal Moments and Congruences
in Short Intervals.

Run with Python 3.9+ and SymPy, with assertions enabled. The calculations
test identities and examples, not the asymptotic estimates.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd, prod

import sympy as sp


@lru_cache(None)
def phi(j):
    return int(sp.totient(j))


@lru_cache(None)
def ramanujan(j, h):
    # Sum of zeta^h over primitive j-th roots of unity.
    return sum(a * int(sp.mobius(j // a)) for a in sp.divisors(gcd(j, h)))


def taylor_gram(mult, n):
    # (BA)^* (BA), via Ramanujan sums. This never constructs A.
    def entry(i, k):
        return sum(ramanujan(j, abs(k-i)) *
                   sum(comb(i, t)*comb(k, t) for t in range(m))
                   for j, m in mult.items())
    return sp.Matrix([[entry(i, k) for k in range(n)] for i in range(n)])


def remainder_matrix(mult, n):
    # Independent construction via Euclidean division over the integers.
    x = sp.Symbol("x")
    f = sp.Poly(prod(sp.cyclotomic_poly(j, x)**m for j, m in mult.items()), x)
    deg = int(f.degree())
    columns = []
    for i in range(n):
        poly = sp.Poly(x**i, x, domain=sp.ZZ).rem(f)
        columns.append([poly.nth(k) for k in range(deg)])
    return sp.Matrix(columns).T


def determinant_test(mult, n):
    assert all(1 <= j <= mult[1] and sp.mobius(j) != 0 for j in mult)
    a = remainder_matrix(mult, n)
    deg = sum(phi(j)*m for j, m in mult.items())
    assert deg <= n and a[:, :deg] == sp.eye(deg)
    gram = taylor_gram(mult, n)
    head = gram[:deg, :deg]
    assert gram == a.T * head * a
    expected = 1
    for j, m in mult.items():
        # Cyclotomic discriminant and prime-ratio resultant factors.
        disc = j**phi(j) // prod(p**(phi(j)//(p-1)) for p in sp.factorint(j))
        expected *= disc**(m*m)
        for k, b in mult.items():
            if k % j == 0 and sp.isprime(k//j):
                expected *= (k//j)**(2*phi(j)*m*b)
    assert head.det(method="domain-ge") == expected
    hadamard = prod(sum(comb(i, t)**2 for i in range(n))**phi(j)
                    for j, m in mult.items() for t in range(m))
    assert 0 < expected * (a*a.T).det(method="domain-ge") <= hadamard
    print(f"determinant, remainders, Hadamard: r={mult[1]} D={deg} n={n}")
    return a


def words_test(a, r):
    n = a.cols
    # Compress only by equal remainders, then compare the first r moments.
    columns = [tuple(map(int, a[:, i])) for i in range(n)]
    moments = [tuple(comb(i, t) for t in range(r)) for i in range(n)]
    by_rem = {}
    for mask in range(1 << n):
        indices = [i for i in range(n) if mask & (1 << i)]
        rem = tuple(sum(columns[i][k] for i in indices) for k in range(a.rows))
        vec = tuple(sum(moments[i][k] for i in indices) for k in range(r))
        assert by_rem.setdefault(rem, vec) == vec
    count = len(set(by_rem.values()))
    assert count <= len(by_rem) < 2**n
    print(f"binary n={n}: {count} vectors <= {len(by_rem)} remainders < {2**n} words")


def graph_test(r):
    # Compare the two descriptions of b_j coefficient by coefficient in log p.
    w = {j: Fraction(phi(j), j*j) for j in range(1, r+1) if sp.mobius(j) != 0}
    direct = defaultdict(Fraction)
    formula = defaultdict(Fraction)
    for j in w:
        for p in sp.primerange(2, r//j + 1):
            if j*p in w:
                direct[j, p] += w[j]/p
                direct[j*p, p] += w[j]/p
            if j % p:
                formula[j, p] += w[j]/p
        for p in sp.factorint(j):
            formula[j, p] += w[j]*p/(p-1)
    assert direct == formula
    print(f"weighted degree: r={r}, {len(w)} vertices, {len(direct)//2} edges")


def congruence_test():
    # An arithmetic progression of primes used in check_moments.py.
    primes = [1_000_061_577_181 + 30*i for i in range(6)]
    assert all(sp.isprime(p) for p in primes)
    d, r, n = 4, 2, len(primes)
    modulus = prod(primes)
    u = [modulus//p for p in primes]
    total = sum(u)
    classes = defaultdict(list)
    for a in product(range(d), repeat=n):
        key = tuple(sum(x*comb(i, k) for i, x in enumerate(a)) for k in range(r))
        classes[key].append(sum(x*t for x, t in zip(a, u)))
    chosen = max(classes.values(), key=len)
    offset = min(chosen)
    roots = {y-offset for y in chosen}
    assert len(roots) == len(chosen) == 43
    assert len(roots)*len(classes) >= d**n
    assert all(len({y % p for y in roots}) <= d for p in primes)
    disc = prod(((i-j)*total)**2 for i in range(d) for j in range(i))
    assert gcd(disc, modulus) == 1
    assert all(prod(y+offset-j*total for j in range(d)) % modulus == 0 for y in roots)
    # epsilon=5/12, so the window length is M^(7/12).
    assert min(roots) == 0 and max(roots)**12 < modulus**7
    print(f"split quartic: {len(roots)} distinct roots in [0,M^(7/12)), gcd(disc,M)=1")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are checked.")
    for mult, n in [({1: 2, 2: 1}, 11), ({1: 3, 2: 2, 3: 1}, 15),
                    ({1: 6, 2: 3, 3: 2, 5: 1, 6: 1}, 36),
                    ({1: 10, 2: 5, 3: 3, 5: 2, 6: 1, 7: 1, 10: 1}, 100)]:
        a = determinant_test(mult, n)
        if n <= 15:
            words_test(a, mult[1])
    graph_test(500)
    congruence_test()
