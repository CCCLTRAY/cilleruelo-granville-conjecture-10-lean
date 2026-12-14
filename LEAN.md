# Cilleruelo–Granville Conjecture 10 in Lean

The target is [Conjecture 10, page 8 of the 2006 preprint](https://arxiv.org/pdf/math/0608109#page=8). The statement in [CG10Full.lean](CG10Full.lean) concerns every positive modulus, and every positive real epsilon. It even permits the tables to vary with the modulus. Mathematically the natural numbers in the range ending at the ceiling of the real cutoff are precisely the nonnegative integers strictly below the cutoff.

* `CG10.prescribed_residues` counts the integers meeting every list condition. Read it with `CG10.solutions`, defined at the end of [CG10.lean](CG10.lean).
* `CG10.cilleruelo_granville_10` uses the equivalent condition that the set of solutions occupies at most d classes at every full prime power dividing the modulus.
* `CG10.conjecture10` and `CG10.lists` in [CG10.lean](CG10.lean) deliberately expose the input `UniformFormsBound`. The file [CG10Full.lean](CG10Full.lean) supplies its proof from [Bounds.lean](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). There is no extra number-theoretic assumption in either final theorem.

The separate [Example31.lean](Example31.lean) verifies a witness at modulus 1,141,140 and proves that every uniform constant for d = 4 and epsilon = 1/2 is at least 31. Its proof uses kernel reduction. The general asymptotic lower bound is a paper result.

## Building

Use the Lean version in `lean-toolchain` and a short checkout path. The 646 Lean source files in `OAI/` are included. Mathlib is pinned by the manifest and fetched separately. From this directory, the usual Lake commands are

```sh
lake exe cache get
lake build CG10Full Example31
lake env lean Check.lean
lake env leanchecker -v CG10 CG10Full OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
```

For a kernel replay in an empty environment, use `lake env leanchecker -v --fresh CG10Full`. This includes imported declarations and takes substantially longer. [verification.txt](verification.txt) records the local checks. Here the compilation used direct invocations of Lean in dependency order, with the pinned Mathlib cache. The Lake configuration is provided for conventional rebuilds.

## Proof map

1. `Forest` is the type of idempotent maps, so every connected component is a star with a central representative. The map `frame` replaces nonrepresentatives by differences from the corresponding centers. The matrix is its own inverse.
2. `grid` dehomogenizes the exceptional equation and avoids its zero set and collisions. It uses the individual-degree form of the combinatorial Nullstellensatz.
3. `rad_pay` handles primes away from the modulus. `val_drop` uses the full prime power dividing the modulus. `local_gain` chooses a separate star forest at each finite place.
4. `total_gain` uses the product formula. `bound_for` applies the height estimate, discarding the nonnegative archimedean gain. The choice of k guarantees k times epsilon is at least d plus four.
5. The companion paper also discusses partial agreement, polynomial roots and a lower bound. Those extensions are outside the Lean targets in this directory.

## Credit

The dependency sources are a port of OpenAI's Lean work. The layout, rational norms and a few algebraic steps draw on Max Guillabert's work on a separate divisor problem. See [NOTICE](NOTICE), [OAI/PATCHES.md](OAI/PATCHES.md) and [OAI/SHA256SUMS](OAI/SHA256SUMS). The local formal proof establishes the displayed statement, and no claim of priority or peer review is made.
