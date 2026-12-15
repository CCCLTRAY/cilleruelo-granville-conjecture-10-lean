"""Finite checks of the two reductions. Python 3, integer arithmetic only.

This script illustrates the construction. It does not prove the theorem.
Each test uses epsilon = u / v and delta = 2u / (v-u).
"""
from math import gcd, isqrt


def powers(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            b = 1
            while n % p == 0:
                n //= p
                b *= p
            yield p, b
        p += 1
    if n > 1:
        yield n, n


def admissible(M, S):
    return all(len({s % b for s in S}) <= 2 for p, b in powers(M))


def translated(T):
    return sorted(t - min(T) for t in T)


def normalize(M, S):
    g = gcd(M, *(s - S[0] for s in S))
    T = sorted((s - min(S)) // g for s in S)
    D = M // g
    assert len(T) == len(S) and admissible(D, T)
    for p, b in powers(D):
        assert len({s % p for s in T}) == 2
    return D, T


def primitive_example(M, S, u, v):
    assert 0 < u < v and S and admissible(M, S)
    assert min(S) >= 0 and max(S)**v < M**(v-u)
    D, T = normalize(M, S)
    assert max(T)**v < D**(v-u)
    if D % 2 == 0:
        h = D & -D
        groups = {}
        for t in T:
            groups.setdefault(t % h, []).append(t)
        largest = max(groups.values(), key=len)
        S1 = [t // h for t in translated(largest)]
        D, T = normalize(D // h, S1)
    assert len(T) * 2 >= len(S) and max(T)**v < D**(v-u) and D % 2
    if D == 1:
        assert len(T) == 1
        return 1, 2, 9, [0]
    # The densest of eight half-open intervals. Compute floors by powers.
    groups = {}
    for t in T:
        j = max(k for k in range(8) if k**v * D**(v-u) <= (8*t)**v)
        groups.setdefault(j, []).append(t)
    U = translated(max(groups.values(), key=len))
    assert 16 * len(U) >= len(S) and (8*max(U))**v < D**(v-u)
    c = 0
    for p, b in powers(D):
        R = sorted({t % b for t in T})
        assert len(R) == 2 and (R[0]-R[1]) % p
        c -= sum(R) * pow(2 * (D//b), -1, b) * (D//b)
    # Moving the selected cluster to start at 0 changes its translating shift.
    c = (c + min(max(groups.values(), key=len))) % D
    m = 1
    while m**v < D**u:
        m *= 2
    r = D + (m*c) % (2*D)
    assert D <= r < 3*D and r % 2
    q, a = m*D, r*r
    X = [r+m*t for t in U]
    assert gcd(a, q) == 1 and all((x*x-a) % q == 0 for x in X)
    indices = [(x*x-a)//q for x in X]
    N = indices[-1]+1
    assert N**v < D**(v-u)
    assert q**(v-u) > N**(v+u) and a**(v-u) > N**(2*v)
    return N, q, a, indices


def check_forward(N, q, a, u, v):
    # delta = 2u/(v-u), epsilon_minus = u/(v+u)
    if gcd(a, q) != 1 or (q**(v-u) <= N**(v+u)
                          and abs(a)**(v-u) <= N**(2*v)):
        return 0
    X = []
    for i in range(N):
        t = a + i*q
        if t >= 0 and isqrt(t)**2 == t:
            X.append(isqrt(t))
    if not X:
        return 0
    assert (max(X)-min(X))**(v+u) < q**v
    h = q & -q
    R = sorted({x % h for x in X})
    assert len(R) <= 4
    for A in (R[:2], R[2:]):
        assert admissible(q, [x-min(X) for x in X if x % h in A])
    return 1


def main():
    result = primitive_example(257*263, [0, 257, 263, 520], 1, 4)
    assert result == (3121, 2162912, 37811969209, [0, 1510, 1546, 3120])
    print("Worked example (N, q, a, certified indices)", result)
    total = 0
    for M in range(1, 65):
        # All nonempty admissible sets for epsilon = 1/2.
        h = isqrt(M-1)+1
        for mask in range(1, 1 << h):
            S = [i for i in range(h) if mask >> i & 1]
            if admissible(M, S):
                primitive_example(M, S, 1, 2)
                total += 1
    print("Exhaustive small reverse cases", total)
    total = 0
    for b in range(51, 121, 2):
        for c in range(123, 195, 2):
            if gcd(b, c) > 1:
                continue
            for g in [1, 3, 8, 9]:
                M = g*b*c
                S = [g*s+7 for s in (0, b, c, b+c)]
                if S[-1]**6 < M**5:
                    primitive_example(M, S, 1, 6)
                    total += 1
    print("Structured reverse cases", total)
    total = sum(check_forward(N, q, a, 1, 5)
                for N in range(1, 12) for q in range(1, 121)
                for a in range(-90, 181))
    print("Nonempty forward cases", total)


if __name__ == "__main__":
    main()
