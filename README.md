# Congruences in short intervals and squares in arithmetic progressions

[Sharp gap](Squares/Gap.lean) · [BGP](Squares/BGP.lean) · [CG10](CG10Full.lean) · [CG11](CG11.lean) · [Proof guide](LEAN.md) · [Verification log](verification-split.txt) · [Related work](RELATED.md) · [中文说明](README.zh-CN.md)

| Paper | Files | Scope |
|---|---|---|
| 1. The Maximum Number of Squares in an Arithmetic Progression | [PDF](paper/squares-in-arithmetic-progressions.pdf) · [TeX](paper/squares-in-arithmetic-progressions.tex) | Both maxima, all ties, the sharp relative gap, uniform congruence estimates and the two-way height comparison. Section 5 specifies the Lean coverage. |
| 2. Cyclotomic Polynomials, Equal Moments and Congruences in Short Intervals | [PDF](paper/cyclotomic-polynomials-and-congruences.pdf) · [TeX](paper/cyclotomic-polynomials-and-congruences.tex) | Growth of the constants, moment counts and bounds with a prescribed number of prime factors. Section 9 distinguishes the paper proofs from the Lean results. |
| Original combined manuscript | [PDF](paper/congruences-and-squares.pdf) · [TeX](paper/congruences-and-squares.tex) | Preserved unchanged from [d21cece](https://github.com/CCCLTRAY/cilleruelo-granville-conjecture-10-lean/tree/d21cece6ca40a63f0129cc8c8783a5b339c98ebe). Paper 2 addresses the upper bound question in Section 7 of this archive. |

How many integers in a short interval can survive simultaneous congruence restrictions? At most four allowed residues at each of ten different primes can give over a million possibilities modulo their product. [Cilleruelo and Granville's Conjecture 10](https://arxiv.org/pdf/math/0608109#page=8) asks whether only a bounded number of them can occur together near zero.

**Status.** The Lean proofs cover Conjectures 10 and 11, weighted partial agreement, ramified polynomial congruences, lower bounds, the two-way height comparison and both eventual maxima of squares, including all ties. The upper bounds use the [linear forms theorem](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) from OpenAI's mathematical work. Its proof is included. The formalized lower bounds use only Mathlib. The drafts have not been independently reviewed. We make no priority claim.

## Squares in arithmetic progressions

For positive $N,q$ and an integer $a$, write $Q(N;q,a)$ for the number of squares among $a+qn$ for $0\le n<N$. Zero counts. The theorem [Squares.exact_all](Squares/BGP.lean) gives, for every sufficiently large $N$ and **all** positive steps and integer first terms,

$$
\max_{q,a} Q(N;q,a)=Q(N;24,1)=k+1,\qquad h_k<N\le h_{k+1},
$$

where $h_{2b}=b(3b+1)/2$ and $h_{2b+1}=(b+1)(3b+2)/2$. All ties have the form $(q,a)=z^2(24,1+24r)$ with $z\ge1$ and either $h_k-N+1\le r\le0$ or $r=1$ and $N=h_{k+1}$. This proves the [1992 eventual assertion of Bombieri, Granville and Pintz](https://dms.umontreal.ca/~andrew/PDF/SquaresinAPs.pdf) in the formalization [Squares.BGP](Squares/Reduction.lean). The Lean theorem asserts existence of a threshold. The stronger assertion for every $N\ge6$ remains outside the result.

**What happens after removing the entire family?** Exclude every pair in $\mathcal F=\{z^2(24,1+24r):z,r\in\mathbb Z,\ z\ne0\}$, including shifts that miss the maximum. Theorem 3 of the [paper](paper/congruences-and-squares.pdf) gives, for sufficiently large $N$,

$$
\max_{(q,a)\notin\mathcal F} Q(N;q,a)
=\max\{Q(N;120,1),Q(N;120,49)\}
=\frac{16}{\sqrt{120}}\sqrt N+O(1).
$$

The difference between the restricted maximum and $(16/\sqrt{120})\sqrt N$ has absolute value at most one. Each candidate strictly beats the other at infinitely many lengths. The Lean theorem [`Squares.Second.exact`](Squares/Second.lean) includes the maximum, the error bound, both infinite sets and the complete list of ties. The [integer checks](examples/check_extrema.py) exercise the endpoints separately.

**The sharp proportion.** Write $Q(N)$ for the unrestricted maximum and $Q_2(N)$ for the maximum outside $\mathcal F$. The [gap proof](Squares/Gap.lean) works with the suprema of the two actual sets of counts. It gives

$$
\lim_{N\to\infty} \frac{Q_2(N)}{Q(N)}=\frac{2}{\sqrt5}.
$$

Fix a real $\theta$. The implication $Q(N;q,a)>\theta Q(N)\Rightarrow(q,a)\in\mathcal F$ holds at every sufficiently large length for all pairs exactly when $\theta>2/\sqrt5$. The endpoint fails at $N=(15s^2+s)/2+1$ for every sufficiently large positive integer $s$, witnessed by $1+120n$. See `Squares.Gap.threshold_iff` and `Squares.Gap.endpoint`.

[Nilsson, Theorem 1](https://certxiv.org/abs/certxiv:2612.00101v2) also obtains the eventual square maximum and uniqueness up to scaling at jumps under a height hypothesis, in a result covering all fixed powers. Paper 1 discusses this overlap in §1.2.

**Height comparison.** The two-residue problem controls primitive progressions in both directions. Let $C_2(\varepsilon)$ denote the best constant of Conjecture 10 for two residues. For primitive pairs let $K_\cup(\delta)$ be the supremum of the counts under $q>N^{1+\delta}$ or $|a|>N^{2+\delta}$. For $K_\cap$ require both $q>N^{1+\delta}$ and $a>N^{2+\delta}$. Then

$$
C_2\left(\frac{\delta}{2+\delta}\right)\le16 K_\cap(\delta)
\le16 K_\cup(\delta)\le32 C_2\left(\frac{\delta}{2+2\delta}\right).
$$

See [the forward bound](Squares/Forward.lean), [the reverse construction](Squares/Reverse.lean), [the optimal constants](Squares/Threshold.lean) and [the transfer of both limit rates](Squares/Rates.lean). The two-list and quadratic-polynomial constants agree exactly. For either height threshold the normalized lower limit is at least $2(\log 2)^2$. Paper 2 gives a stronger lower bound on a different scale.

Section 4 of Paper 1 gives sufficient starting lengths $\max\{2^{60},4C_2(1/4)^2\}$ for Theorem 1 and $\max\{2^{72},4C_2(1/4)^2\}$ for Theorem 3. The first sufficient length is a paper result. The second is formalized as [`Squares.Second.onset`](Squares/Second.lean). Section 8 of Paper 2 shows that $C_2(1/4)\le D_9(1/3)+9$, where $D_k(\tau)$ is the least degree of an exceptional equation for the linear forms inequality (LF) with no additive constant. A useful numerical value of this degree is unknown.

## The congruence statement

Fix a positive integer $d$ and a real $\varepsilon>0$. For each positive modulus $M$ and each full prime power $q=p^{v_p(M)}$ dividing $M$, choose at most $d$ allowed residues $\Omega(q)$. Then

$$
\#\{x\in\mathbb Z : 0\le x<M^{1-\varepsilon},\quad x\bmod q\in\Omega(q)\text{ for every } q\parallel M \text{ a prime power}\}\le N(d,\varepsilon).
$$

The bound is uniform in both $M$ and the choices of residues. Its optimal size remains open.

[Conjecture 11](https://arxiv.org/pdf/math/0608109#page=9) asks for the same conclusion for roots of a monic integer polynomial $f$ of degree $d\ge 2$ modulo $M$. It assumes $p\nmid\operatorname{disc}(f)$ whenever $p^2\mid M$. The constant is independent of the coefficients of $f$. The authors already explain the reduction to Conjecture 10. Our Lean proof includes the discriminant argument and uniqueness of lifts.

| Result | Where to check it |
|---|---|
| The original question for prescribed lists | [`CG10.prescribed_residues`](CG10Full.lean) and [`CG10.solutions`](CG10.lean) |
| Equivalent formulation for an arbitrary finite set | [`CG10.cilleruelo_granville_10`](CG10Full.lean) |
| Polynomial roots with the original discriminant condition | [`CG11.cilleruelo_granville_11`](CG11.lean) and [local argument](CG11Local.lean) |
| Partial agreement in arbitrary intervals, with a weighted budget over all prime-power levels | [`Agreement.interval`](AgreementFull.lean) |
| Polynomial roots with arbitrary ramification, including zero discriminant | [`Ramified.polynomial_interval`](Ramified.lean) |
| Matching moments for arbitrarily large squarefree moduli | [`Moments.lower_bound_10`](LowerBound.lean) and [`Moments.lower_bound_11`](PolynomialLower.lean) |
| Growth of both optimal constants | [`Moments.liminf_10` and `Moments.liminf_11`](Optimal.lean) |
| A lower bound of 31 for $d=4$, $\varepsilon=1/2$ | [`CG10.lower_bound_31`](Example31.lean) |

## How large must the constant be?

Write $U_d(\varepsilon)$ for either optimal constant, $C_d(\varepsilon)$ for lists or $P_d(\varepsilon)$ for polynomials. For $d\ge 2$ the Lean proofs give

$$
\liminf_{\varepsilon\downarrow0}\varepsilon^2 \log(1/\varepsilon)\log U_d(\varepsilon)
\ \ge\ \frac{(\log d)^2}{2}.
$$

The [witnesses](Growth.lean) can have arbitrarily large squarefree modulus. For Conjecture 11 they use split monic polynomials whose discriminants are coprime to the modulus. The elementary construction partitions the modulus into $n$ pairwise coprime blocks. Individual blocks can be composite. The construction with exactly $n$ primes uses Tao and Ziegler in the paper. The [earlier short note](paper/crt-agreement.pdf) is retained for reference.

**Stronger paper result.** Theorem 1 of Paper 2 gives the following lower bound by counting remainders modulo products of cyclotomic polynomials. Here $\gamma$ is Euler's constant.

$$
\liminf_{\varepsilon\downarrow 0}
\frac{\varepsilon^2\log(1/\varepsilon)}{\log\log(1/\varepsilon)}
\log U_d(\varepsilon)\ \ge\ \frac{\mathrm e^\gamma}{4}(\log d)^2.
$$

This would rule out (19) of the archived draft even for $d=2$. The optimal order is still unknown. This argument awaits independent review and formalization. Run `python examples/check_cyclotomic.py` with SymPy for [exact finite tests](examples/check_cyclotomic.py).

## Which upper bounds match?

Theorem 4 of Paper 2 gives the following bounds on paper.

Write $T_d(n,\varepsilon)$ for the best list bound with exactly $n$ different primes in $M$. For $d\ge2$ and $0<\varepsilon<1$ we obtain the same estimates for both the list and the polynomial problems.

| Range | Maximum or order |
|---|---|
| $n\varepsilon<1$ | $d^n$ |
| $n\varepsilon=1$ | $d^{n-1}$ |
| $1<n\varepsilon\le2$ | $\asymp_d d^n/\sqrt{1+n-1/\varepsilon}$ |

In Section 7.3 of Paper 2, fixing $r<n\varepsilon<r+1$ with $r$ a fixed positive integer, the particular digit lists on narrow prime progressions have largest cluster of order $d^n n^{-r^2/2}$. This last assertion applies to that family only.

## Proof idea

Choose a fixed number of distinct solutions outside an exceptional polynomial's zero set. At each prime dividing the modulus, select one representative of each occupied residue class. Replace every other coordinate by its difference from that representative. This gives an invertible integer change of basis at each prime. At other primes, a single well-chosen coordinate or difference pays for the local radical term. A linear forms inequality and the product formula then bound the modulus whenever enough solutions exist.

## Reproducing the checks

With Lean managed by Elan, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Check.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Squares
LEAN_NUM_THREADS=1 lake env leanchecker -v CG10 CG10Full CG11Local CG11 AgreementForest Agreement AgreementFull RamifiedLocal Ramified Moments SquarefreeBlocks LowerBound PolynomialLower Growth Optimal Example31
lake env leanchecker --fresh Squares.BGP
python examples/check_agreement.py
python examples/check_transfer.py
python examples/check_moments.py
python examples/check_extrema.py
```

The local build used Lean 4.35.0-rc2 and the pinned Mathlib revision. See the [build notes](LEAN.md) and [current checks](verification-split.txt) for the direct Lean compilation, statement types, axiom lists and module replays. A [fresh kernel replay of an earlier revision of Squares.BGP](verification-bgp-fresh.txt) checked its import chain from an empty environment. The current log covers the new modules in their imported environments. The [earlier log](verification.txt) records an additional replay of `CG10Full` from an empty environment and separate `lean4lean` checks on the original proof and numerical example.

## Credit

The problem is due to Javier Cilleruelo and Andrew Granville in their [2006 preprint](https://arxiv.org/abs/math/0608109), published in [2007](https://doi.org/10.1090/crmp/043/12). They credit Bjorn Poonen with the 1995 question for $d=4$ and $\varepsilon=1/2$.

The 646 files in [OAI/](OAI/) are the [Max Guillabert port](https://github.com/max-otc/crx-erdos-886/tree/31d5dd97c997752523aa71c154dc4436db5a9fa8) of [OpenAI's Lean sources](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). [NOTICE](NOTICE) describes the adaptations in this repository. See also [patch notes](OAI/PATCHES.md), [source hashes](OAI/SHA256SUMS) and the [Apache 2.0 license](LICENSE).
