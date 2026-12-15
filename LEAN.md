# Congruences and squares in Lean

The [combined paper](paper/congruences-and-squares.pdf) records the scope at the earlier revision. The sharp relative gap below extends that development. The starting point is [Conjecture 10, page 8 of the 2006 preprint](https://arxiv.org/pdf/math/0608109#page=8). The statement in [CG10Full.lean](CG10Full.lean) concerns every positive modulus, and every positive real epsilon. It even permits the tables to vary with the modulus. Mathematically the natural numbers in the range ending at the ceiling of the real cutoff are precisely the nonnegative integers strictly below the cutoff.

* `CG10.prescribed_residues` counts the integers meeting every list condition. Read it with `CG10.solutions`, defined at the end of [CG10.lean](CG10.lean).
* `CG10.cilleruelo_granville_10` uses the equivalent condition that the set of solutions occupies at most d classes at every full prime power dividing the modulus.
* `CG10.conjecture10` and `CG10.lists` in [CG10.lean](CG10.lean) deliberately expose the input `UniformFormsBound`. The file [CG10Full.lean](CG10Full.lean) supplies its proof from [Bounds.lean](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). There is no extra number-theoretic assumption in either final theorem.

The separate [Example31.lean](Example31.lean) verifies a witness at modulus 1,141,140 and proves that every uniform constant for d = 4 and epsilon = 1/2 is at least 31. The general asymptotic lower bound is proved in [Growth.lean](Growth.lean) and [Optimal.lean](Optimal.lean).

## From two residues to exact extremizers

[Squares.lean](Squares.lean) imports the two endpoints. [BGP](Squares/BGP.lean) imports CG10Full and the forward comparison. Here `quadratic_height` discharges `Height 2 1 L` before invoking `exact_of_estimates`. The latter is the reduction of the [earlier squares repository](https://github.com/CCCLTRAY/squares-in-progressions-lean/tree/df4d61ab36473f930eec3f66c7d6a05b41a25582), ported to the current Lean version. No five-node estimate or additional hypothesis occurs in `exact_all`.

[Forward](Squares/Forward.lean) and [Reverse](Squares/Reverse.lean) import only local arithmetic and Mathlib. The reverse argument uses [Normalize](Squares/Normalize.lean) to divide out the common scale and [Center](Squares/Center.lean) to realize the surviving points as square roots in a primitive progression. [Threshold](Squares/Threshold.lean) uses Optimal for the suprema. It proves both boundedness statements before taking natural suprema. [Rates](Squares/Rates.lean) places the factor four inside the extended-real limits on the list side.

The Lean proof of Theorem 1 establishes the eventual classification. The paper gives an additional sufficient starting length for that theorem.

### The exact maximum outside the first family

* [SecondPositions](Squares/SecondPositions.lean) defines the roots and positions for 1 and 49 modulo 120. It proves the square equivalence for all integer indices and the span inequality by translation through one period.
* [SecondWindows](Squares/SecondWindows.lean) uses the general block criterion in [Windows](Squares/Windows.lean). The theorem `windows` handles all integral shifts. The bounds on twice the indexed root give `close`, an integer version of the error bound one. The identities in `jumps` distinguish the two winners.
* [SecondLocal](Squares/SecondLocal.lean) proves $\rho^6\le 128^6 q$ for primitive pairs by induction on the least prime. Two kernel-checked finite inequalities verify the rounding in the small-prime table. The theorem `gap` isolates steps 24 and 120 above squared coefficient two.
* [SecondReduction](Squares/SecondReduction.lean) keeps the comparison length fixed during descent. A shorter progression of length at most $N/2+1$ fails the benchmark even at the best local coefficient. Square scaling preserves every hit.
* [Second](Squares/Second.lean) obtains the height bound from `upper_aux`. The theorem `Squares.Second.exact` includes the sufficient onset in terms of $C_2(1/4)$, a greatest element of the restricted set, an error of at most one, all equality cases, and both infinite sets of strict wins. [Check.lean](Check.lean) prints all definitions and the axiom reports.

Run `python examples/check_extrema.py` for finite tests of the local coefficients and the window endpoints.

The formal argument uses the additive constant in the linear forms theorem. In the archived long version, the alternative geometric derivation in Section 2.1 and the degree estimate in terms of $D_k(\tau)$ in Section 7 are outside the formalization.

### Sharp relative gap

[Squares/Gap.lean](Squares/Gap.lean) defines `best` and `outside` as suprema of the two actual sets of counts. The exclusion in the second set applies to all of `Squares.Family`, even to shifts losing at that particular length.

* `Squares.Gap.ratio_limit` proves convergence of the quotient to $2/\sqrt5$ using error bounds of one and the eventual identifications of the suprema.
* `jump_strict` proves $2Q(N;24,1)/\sqrt5 < Q(N;120,1)$ for $N=(15s^2+s)/2+1$ and every integer $s\ge3$. By the first maximum theorem, `endpoint` gives infinitely many violations at the limiting proportion itself.
* `threshold_iff` quantifies over every real threshold, then all sufficiently large lengths, all positive steps and all integer starts. The implication from **strictly exceeding** that proportion of the maximum to family membership holds exactly for thresholds above $2/\sqrt5$.

See [the recheck](verification-split.txt) for the definitions, full theorem types and axiom reports.

## Building

Use the Lean version in `lean-toolchain` and a short checkout path. The 646 Lean source files in `OAI/` are included. Mathlib is pinned by the manifest and fetched separately. From this directory, the usual Lake commands are

```sh
lake exe cache get
lake build
lake env lean Check.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v Squares
LEAN_NUM_THREADS=1 lake env leanchecker -v CG10 CG10Full CG11Local CG11 AgreementForest Agreement AgreementFull RamifiedLocal Ramified Moments SquarefreeBlocks LowerBound PolynomialLower Growth Optimal Example31
```

The prefix `Squares` checks the root module and every `Squares.*` module. Limiting the checker to one worker reduces peak memory. To inspect just the final declaration after building, run `lake env leanchecker -v Squares.Gap`.

For a kernel replay in an empty environment, use `lake env leanchecker --fresh Squares.BGP` ([earlier run](verification-bgp-fresh.txt)), `lake env leanchecker --fresh Squares.Second` or `lake env leanchecker -v --fresh CG10Full`. This includes imported declarations and takes substantially longer. [verification.txt](verification.txt) records the local checks. Here the compilation used direct invocations of Lean in dependency order, with the pinned Mathlib cache. The Lake configuration is provided for conventional rebuilds.

## Proof map

1. `Forest` is the type of idempotent maps, so every connected component is a star with a central representative. The map `frame` replaces nonrepresentatives by differences from the corresponding centers. The matrix is its own inverse.
2. `grid` dehomogenizes the exceptional equation and avoids its zero set and collisions. It uses the individual-degree form of the combinatorial Nullstellensatz.
3. `rad_pay` handles primes away from the modulus. `val_drop` uses the full prime power dividing the modulus. `local_gain` chooses a separate star forest at each finite place.
4. `total_gain` uses the product formula. `bound_for` applies the height estimate, discarding the nonnegative archimedean gain. The choice of k guarantees k times epsilon is at least d plus four.

## Extensions

* [CG11Local.lean](CG11Local.lean) proves simplicity via a resultant identity, uniqueness of lifts by factoring the difference polynomial, and the prime-power count by injecting into the roots over a finite field. [CG11.lean](CG11.lean) gives the literal filtered range of Conjecture 11. Quantification over the polynomial comes after the choice of the bound.
* [AgreementForest.lean](AgreementForest.lean) orders the chosen points once. Each point connects to an earlier point at the largest level where both are active and congruent. At each level, only the first point of an occupied class can lose credit. The integer matrix is triangular with unit diagonal entries up to sign. [Agreement.lean](Agreement.lean) sums the inequalities over places. [AgreementFull.lean](AgreementFull.lean) supplies the linear forms bound, then translates back to any integer interval. The parameter $d$ in the budget can be real.
* [RamifiedLocal.lean](RamifiedLocal.lean) works in the algebraic closure of the p-adics. For the distance $t$ to a closest root it proves $t^d\le |f(x)|_p$ and $t^2|\operatorname{disc}(f)|_p\le |f(x)|_p^2$. The latter uses the product of the derivatives at all roots, counted with multiplicity. [Ramified.lean](Ramified.lean) encodes the ceiling exponent by the equivalent strict test in `lt_depth`. This handles a zero discriminant without an infinite valuation in Lean.

## Lower bounds

* [Moments.lean](Moments.lean) partitions all $d^n$ words by their first $r$ binomial moments. Writing $q_i=A+iR$, $M=\prod q_i$, $Y_j=\sum_i a_i\binom{i}{j}M/q_i$ and $m_j=\sum_i a_i\binom{i}{j}$ gives the exact recurrence $(A+jR)Y_j+(j+1)RY_{j+1}=M m_j$. Subtraction for matching words bounds their diameter.
* [SquarefreeBlocks.lean](SquarefreeBlocks.lean) sieves the starting point of the progression with step $(4n+d)!$. [LowerBound.lean](LowerBound.lean) uses the exponent gap to absorb the diameter constant. [PolynomialLower.lean](PolynomialLower.lean) builds a split polynomial and verifies separability modulo every prime of the modulus. The conclusion gives arbitrarily large squarefree moduli. Counting exactly $n$ prime factors in Proposition 10 of the combined paper remains outside this formalization. So do Corollary 11, the Chebyshev refinement, the Fourier estimates and the quantitative criterion in Sections 5.3 to 7.
* [Growth.lean](Growth.lean) estimates $\binom nk\varepsilon^k\le(1+\varepsilon)^n$ and controls both floors in the parameter choice. The statements `growth_10` and `growth_11` give witnesses for every sufficiently small positive epsilon. These imports use only Mathlib. [Optimal.lean](Optimal.lean) imports the upper bounds to justify the natural-number suprema, then proves the liminf statements in the extended real line.

The [current log](verification-split.txt) records the project source hashes, direct compilation with warnings promoted to errors, the declarations in [Check.lean](Check.lean), and module replays in their imported environments.

## Credit

The dependency sources are a port of OpenAI's Lean work. The layout, rational norms and a few algebraic steps draw on Max Guillabert's work on a separate divisor problem. See [NOTICE](NOTICE), [OAI/PATCHES.md](OAI/PATCHES.md) and [OAI/SHA256SUMS](OAI/SHA256SUMS). The local formal proof establishes the displayed statement, and no claim of priority or peer review is made.
