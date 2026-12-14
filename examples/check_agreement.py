"""Finite checks for the CRT paper. Only the Python standard library is used.

Run with py -3 check_agreement.py --write to regenerate the two JSON certificates.
The assertions use exact integers. This program does not test the Diophantine input.
"""
import argparse
import itertools as it
import json
from math import comb, gcd, isqrt, prod
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parent

def is_prime(n):
    return n > 1 and all(n % a for a in range(2, isqrt(n) + 1))

def example(A, R, n, d, moment_tuple, eps_num, eps_den):
    qs = [A + i * R for i in range(n)]
    assert len(set(qs)) == n and all(q > d and is_prime(q) for q in qs)
    M = prod(qs)
    u = [M // q for q in qs]
    U = sum(u)
    words = []
    ys = []
    for a in it.product(range(d), repeat=n):
        key = tuple(sum(c * comb(i, j) for i, c in enumerate(a))
                    for j in range(len(moment_tuple)))
        if key == moment_tuple:
            words.append(a)
            ys.append(sum(c * b for c, b in zip(a, u)))
    shift = min(ys)
    xs = [y - shift for y in ys]
    assert len(set(xs)) == len(xs) == len(set(y % M for y in ys))
    assert min(xs) == 0 and max(xs) ** eps_den < M ** (eps_den - eps_num)
    rows = [sorted({x % q for x in xs}) for q in qs]
    assert all(len(row) == d for row in rows)
    roots = [s * U - shift for s in range(d)]
    assert all(prod(x - z for z in roots) % M == 0 for x in xs)
    disc = prod((i - j)**2 for i, j in it.combinations(roots, 2))
    assert gcd(M, disc) == 1
    # Strings avoid rounding if these integers are later read in JavaScript.
    return dict(A=A, R=R, n=n, d=d, binomial_moments=moment_tuple,
                epsilon=[eps_num, eps_den], primes=qs, modulus=str(M),
                shift=str(shift), diameter=str(max(xs)), count=len(xs),
                allowed=rows, polynomial_roots=list(map(str, roots)),
                candidates=[dict(digits=a, x=str(x)) for a, x in zip(words, xs)])

def valuation(a, p):
    assert a != 0
    t = 0
    while a % p == 0:
        t += 1
        a //= p
    return t

def check_local(xs, depths, p, e):
    """Count all paid edges on every level, and verify the inverse basis."""
    k = len(xs)
    order = sorted(range(k), key=lambda i: -depths[i])
    edges = {}
    done = []
    for i in order:
        w, parent = max(((min(depths[i], valuation(xs[i]-xs[j], p)), j)
                         for j in done), default=(0, None))
        if w:
            edges[i] = parent
        done.append(i)
    y = [xs[edges[i]] - x if i in edges else x for i, x in enumerate(xs)]
    z = [None] * k
    for i in order:
        z[i] = z[edges[i]] - y[i] if i in edges else y[i]
    assert z == list(xs)
    paid = sum(valuation(xs[i] - xs[j], p) for i, j in edges.items())
    cost = 0
    for h in range(1, e + 1):
        active = [i for i in order if depths[i] >= h]
        classes = len({xs[i] % (p**h) for i in active})
        actual = sum(i in edges and (xs[i] - xs[edges[i]]) % (p**h) == 0
                     for i in active)
        assert actual == len(active) - classes
        cost += classes
    assert paid >= sum(depths) - cost

def local_tests():
    count = 0
    for k in range(2, 6):
        for xs in it.combinations(range(1, 9), k):
            for tt in it.product(range(4), repeat=k):
                check_local(xs, tt, 2, 3)
                count += 1
    rng = Random(10601215)
    for _ in range(5000):
        p, e = rng.choice([2, 3, 5, 7, 11]), rng.randint(1, 8)
        k = rng.randint(2, 16)
        xs = rng.sample(range(1, 1500), k)
        tt = [rng.randint(0, e) for _ in range(k)]
        check_local(xs, tt, p, e)
        count += 1
    return count

def check_small():
    moduli = (4, 3, 5, 7, 11, 13, 19)
    lists = (range(4), range(3), (0,1,2,3), (0,2,3,5), (0,4,5,10),
             (0,1,2,3), (0,9,10,18))
    M = prod(moduli)
    assert M == 1141140
    xs = [x for x in range(isqrt(M-1)+1)
          if all(x % q in A for q, A in zip(moduli, lists))]
    assert xs == [0, 66, 143, 170, 208, 247, 275, 313, 341, 352, 390, 418,
                  455, 560, 588, 598, 626, 637, 665, 703, 731, 770, 807, 808,
                  835, 873, 912, 950, 978, 1017, 1055]
    print(f"d=4, eps=1/2: {len(xs)} solutions to the listed conditions at M={M}.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Do not disable Python assertions.")
    data = [example(100000081213, 30, 5, 4, (7, 15), 1, 2),
            example(100174043, 210, 8, 2, (4, 14), 1, 4)]
    assert [item["count"] for item in data] == [15, 8]
    assert int(data[0]["diameter"]) == 180000292582918895403042000
    out = json.dumps(data, indent=2) + "\n"
    cert = ROOT / "crt-certificates.json"
    if args.write:
        cert.write_text(out, encoding="utf-8")
    assert json.loads(cert.read_text(encoding="utf-8")) == json.loads(out)
    for item in data:
        print(f"d={item['d']}, eps={item['epsilon']}: {item['count']} distinct roots, "
              "interval, residue counts, primality, discriminant checked")
    check_small()
    print(f"Verified {local_tests()} local forest cases, with exact integer arithmetic.")
