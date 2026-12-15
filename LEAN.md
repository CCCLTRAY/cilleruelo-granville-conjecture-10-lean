# Congruences and squares in Lean

The [combined paper](paper/congruences-and-squares.pdf) identifies the formal results in Section 8. The starting point is [Conjecture 10, page 8 of the 2006 preprint](https://arxiv.org/pdf/math/0608109#page=8). The statement in [CG10Full.lean](CG10Full.lean) concerns every positive modulus, and every positive real epsilon. It even permits the tables to vary with the modulus. Mathematically the natural numbers in the range ending at the ceiling of the real cutoff are precisely the nonnegative integers strictly below the cutoff.

* `CG10.prescribed_residues` counts the integers meeting every list condition. Read it with `CG10.solutions`, defined at the end of [CG10.lean](CG10.lean).
* `CG10.cilleruelo_granville_10` uses the equivalent condition that the set of solutions occupies at most d classes at every full prime power dividing the modulus.
* `CG10.conjecture10` and `CG10.lists` in [CG10.lean](CG10.lean) deliberately expose the input `UniformFormsBound`. The file [CG10Full.lean](CG10Full.lean) supplies its proof from [Bounds.lean](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). There is no extra number-theoretic assumption in either final theorem.

The separate [Example31.lean](Example31.lean) verifies a witness at modulus 1,141,140 and proves that every uniform constant for d = 4 and epsilon = 1/2 is at least 31. The general asymptotic lower bound is proved in [Growth.lean](Growth.lean) and [Optimal.lean](Optimal.lean).

## From two residues to exact extremizers

[Squares.lean](Squares.lean) imports the two endpoints. [BGP](Squares/BGP.lean) imports CG10Full and the forward comparison. Here `quadratic_height` discharges `Height 2 1 L` before invoking `exact_of_estimates`. The latter is the reduction of the [earlier squares repository](https://github.com/CCCLTRAY/squares-in-progressions-lean/tree/df4d61ab36473f930eec3f66c7d6a05b41a25582), ported to the current Lean version. No five-node estimate or additional hypothesis occurs in `exact_all`.

[Forward](Squares/Forward.lean) and [Reverse](Squares/Reverse.lean) import only local arithmetic and Mathlib. The reverse argument uses [Normalize](Squares/Normalize.lean) to divide out the common scale and [Center](Squares/Center.lean) to realize the surviving points as square roots in a primitive progression. [Threshold](Squares/Threshold.lean) uses Optimal for the suprema. It proves both boundedness statements before taking natural suprema. [Rates](Squares/Rates.lean) places the factor four inside the extended-real limits on the list side.

## Building

Use the Lean version in `lean-toolchain` and a short checkout path. The 646 Lean source files in `OAI/` are included. Mathlib is pinned by the manifest and fetched separately. From this directory, the usual Lake commands are

```sh
lake exe cache get
lake build
lake env lean Check.lean
lake env leanchecker -v CG10 CG10Full CG11Local CG11 AgreementForest Agreement AgreementFull RamifiedLocal Ramified Moments SquarefreeBlocks LowerBound PolynomialLower Growth Optimal Example31 Squares.Positions Squares.Windows Squares.Counting Squares.Descent Squares.Reduction Squares.Local Squares.RootBounds Squares.Lists Squares.Forward Squares.BGP Squares.Normalize Squares.Center Squares.Reverse Squares.Threshold Squares.Rates Squares
```

For a kernel replay in an empty environment, use `lake env leanchecker --fresh Squares.BGP` ([run record](verification-bgp-fresh.txt)) or `lake env leanchecker -v --fresh CG10Full`. This includes imported declarations and takes substantially longer. [verification.txt](verification.txt) records the local checks. Here the compilation used direct invocations of Lean in dependency order, with the pinned Mathlib cache. The Lake configuration is provided for conventional rebuilds.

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
* [SquarefreeBlocks.lean](SquarefreeBlocks.lean) sieves the starting point of the progression with step $(4n+d)!$. [LowerBound.lean](LowerBound.lean) uses the exponent gap to absorb the diameter constant. [PolynomialLower.lean](PolynomialLower.lean) builds a split polynomial and verifies separability modulo every prime of the modulus. The conclusion gives arbitrarily large squarefree moduli. Counting exactly $n$ prime factors in Proposition 8 of the combined paper remains outside this formalization. So do Corollary 9, the Chebyshev refinement, the Fourier estimates and the quantitative criterion in Sections 5.3 to 7.
* [Growth.lean](Growth.lean) estimates $\binom nk\varepsilon^k\le(1+\varepsilon)^n$ and controls both floors in the parameter choice. The statements `growth_10` and `growth_11` give witnesses for every sufficiently small positive epsilon. These imports use only Mathlib. [Optimal.lean](Optimal.lean) imports the upper bounds to justify the natural-number suprema, then proves the liminf statements in the extended real line.

The [combined log](verification-combined.txt) records the project source hashes, direct compilation with warnings promoted to errors, the declarations in [Check.lean](Check.lean), and module replays in their imported environments.

## Credit

The dependency sources are a port of OpenAI's Lean work. The layout, rational norms and a few algebraic steps draw on Max Guillabert's work on a separate divisor problem. See [NOTICE](NOTICE), [OAI/PATCHES.md](OAI/PATCHES.md) and [OAI/SHA256SUMS](OAI/SHA256SUMS). The local formal proof establishes the displayed statement, and no claim of priority or peer review is made.
