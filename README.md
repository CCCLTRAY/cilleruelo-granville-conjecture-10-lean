# Cilleruelo–Granville Conjecture 10 in Lean 4

[Paper (PDF)](paper/crt-agreement.pdf) · [Final theorems](CG10Full.lean) · [Proof](CG10.lean) · [Verification log](verification.txt) · [Related work](RELATED.md) · [中文说明](README.zh-CN.md)

How many integers in a short interval can survive simultaneous congruence restrictions? At most four allowed residues at each of ten different primes can give over a million possibilities modulo their product. [Cilleruelo and Granville's Conjecture 10](https://arxiv.org/pdf/math/0608109#page=8) asks whether only a bounded number of them can occur together near zero.

**Status.** This repository gives an AI-assisted, Lean-checked proof of Conjecture 10. It uses the [linear forms theorem](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) from OpenAI's mathematical work. The final statement has no additional number-theoretic hypothesis. The accompanying research manuscript has not been peer reviewed. We make no priority claim.

## The statement

Fix a positive integer $d$ and a real $\varepsilon>0$. For each positive modulus $M$ and each full prime power $q=p^{v_p(M)}$ dividing $M$, choose at most $d$ allowed residues $\Omega(q)$. Then

$$
\#\{x\in\mathbb Z : 0\le x<M^{1-\varepsilon},\quad x\bmod q\in\Omega(q)\text{ for every } q\parallel M \text{ a prime power}\}\le N(d,\varepsilon).
$$

The bound is uniform in both $M$ and the choices of residues. The proof gives existence of a constant. Its optimal size remains open.

| Result | Where to check it |
|---|---|
| The original question for prescribed lists | [`CG10.prescribed_residues`](CG10Full.lean) and [`CG10.solutions`](CG10.lean) |
| Equivalent formulation for an arbitrary finite set | [`CG10.cilleruelo_granville_10`](CG10Full.lean) |
| A lower bound of 31 for $d=4$, $\varepsilon=1/2$ | [`CG10.lower_bound_31`](Example31.lean) |
| Partial agreement, polynomial congruences and an asymptotic lower bound | [Paper, pp. 1–6](paper/crt-agreement.pdf) · [TeX](paper/crt-agreement.tex) |

The last row consists of paper arguments. The Lean proof addresses Conjecture 10 and the concrete lower bound.

## Proof idea

Choose a fixed number of distinct solutions outside an exceptional polynomial's zero set. At each prime dividing the modulus, select one representative of each occupied residue class. Replace every other coordinate by its difference from that representative. This gives an invertible integer change of basis at each prime. At other primes, a single well-chosen coordinate or difference pays for the local radical term. A linear forms inequality and the product formula then bound the modulus whenever enough solutions exist.

## Reproducing the checks

With Lean managed by Elan, run these commands from the repository root.

```sh
lake exe cache get
lake build CG10Full Example31
lake env lean Check.lean
lake env leanchecker -v --fresh CG10Full
python examples/check_agreement.py
```

The local build used Lean 4.35.0-rc2 and the pinned Mathlib revision. The [build notes](LEAN.md) describe the direct Lean compilation used in the recorded run. The [verification log](verification.txt) includes the exact theorem types, the standard axiom lists and a kernel replay of `CG10Full` from an empty environment. A separate `lean4lean` check replayed the core modules against their imports and, separately, the numerical witness.

## Credit

The problem is due to Javier Cilleruelo and Andrew Granville in their [2006 preprint](https://arxiv.org/abs/math/0608109), published in [2007](https://doi.org/10.1090/crmp/043/12). They credit Bjorn Poonen with the 1995 question for $d=4$ and $\varepsilon=1/2$.

The 646 files in [OAI/](OAI/) are the [Max Guillabert port](https://github.com/max-otc/crx-erdos-886/tree/31d5dd97c997752523aa71c154dc4436db5a9fa8) of [OpenAI's Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). [NOTICE](NOTICE) describes the adaptations in this repository. See also [patch notes](OAI/PATCHES.md), [source hashes](OAI/SHA256SUMS) and the [Apache 2.0 license](LICENSE).
