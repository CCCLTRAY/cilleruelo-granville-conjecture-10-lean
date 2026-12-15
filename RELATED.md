# Scope and related work

Literature check, 15 December 2026

I looked for an earlier proof of the full statement in [Conjecture 10](https://arxiv.org/pdf/math/0608109#page=8). The search found related results and several projects on other questions by the same authors. I did not locate an earlier proof for arbitrary allowed lists at every full prime power, every fixed positive integer $d$ and every $\varepsilon>0$. Indexing delays, unpublished arguments and equivalent formulations make priority uncertain.

## A numbering trap

The preprint's [Theorem 9](https://arxiv.org/pdf/math/0608109#page=7) becomes [Theorem 10](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf#page=8) in the version hosted by Andrew Granville. Its interval exponent approaches $1/d$ from below as the permitted number of solutions grows. [Conjecture 10 in that version](https://dms.umontreal.ca/~andrew/PDF/Conjavi.pdf#page=9) still asks for the range $1-\varepsilon$. The distinction matters already for $d=2$.

## Nearby results

| Reference | What is controlled |
|---|---|
| [Cilleruelo and Granville, §4](https://arxiv.org/pdf/math/0608109#page=8) | Conjecture 11 concerns roots of one monic polynomial with a discriminant condition. The authors describe how Conjecture 10 would imply it. |
| [Cilleruelo and Tenenbaum, *An overlapping theorem with applications*](https://tenenb.perso.math.cnrs.fr/PPP/Overlapping.pdf) | Theorems 3.6–3.7 concern common divisors of large divisors of one integer. |
| [D. S. Ramana, *Arithmetical applications of an identity for the Vandermonde determinant*](https://arxiv.org/abs/math/0703286) | Spacing estimates for divisors and applications to lattice points on conics. |
| [Á. D. Martínez, *On divisors in many congruence classes*](https://doi.org/10.1016/j.disc.2026.115448) | The candidates are divisors of a given integer, with size restrictions on the modulus. |
| [Guruswami, Sahai and Sudan, *Soft-decision decoding of Chinese remainder codes*](https://people.csail.mit.edu/madhu/papers/2000/gss-conf.pdf) | Algorithms for weighted agreement. The companion manuscript studies a uniform bound on the number of qualifying integers. |
| [A Lean development for modular square roots](https://github.com/facebookresearch/atlas-lean/pull/33681) | A Vandermonde estimate for the spacing of roots of a quadratic congruence. |
| [Jarník endpoint project](https://github.com/craigxchen/Jarnik) | A different Cilleruelo–Granville problem about lattice points on short arcs. |

The external theorem used here is [`uniformFormsBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). The specific reduction using star forests, prime-power representatives and the exceptional polynomial is in [CG10.lean](CG10.lean). See [NOTICE](NOTICE) for the prior implementation work we adapted.

## Squares in progressions

The [1992 paper of Bombieri, Granville and Pintz](https://dms.umontreal.ca/~andrew/PDF/SquaresinAPs.pdf) asks about the eventual maximum. [González-Jiménez and Xarles](https://arxiv.org/abs/1301.5122) treat the finite range through 52 and formulate the stronger jump assertion. [Hajdu and Tengely](https://doi.org/10.1007/s11139-020-00331-5) identify the extremal limiting coefficient for a fixed progression. [Kravatskiy](https://arxiv.org/abs/2611.37753) derives a uniform square-root bound assuming a fixed instance of the classical abc inequality.

[Willy Nilsson, Theorem 1, version 2](https://certxiv.org/abs/certxiv:2612.00101v2) treats all fixed powers under the rational empty-boundary specialization of Vojta's height inequality. For squares the statement includes the eventual maximum, the form of a maximizing pair and uniqueness up to scaling at jumps. The overlap is discussed in §1.2 of [the squares paper](paper/squares-in-arithmetic-progressions.pdf). This repository also specifies the complete range of maximizing shifts at each sufficiently large length, classifies the maximum after excluding the entire first family and gives an explicit sequence of strict violations at the sharp threshold. No priority claim is made.

## Search scope

The search covered both versions of the paper and their citation records. The OpenAlex queries for the [book chapter](https://api.openalex.org/works?filter=cites:W1822544575&per_page=100) and the [preprint](https://api.openalex.org/works?filter=cites:W4394637762&per_page=100) returned 62 records combined. [Semantic Scholar](https://www.semanticscholar.org/paper/f02a89ccafb5b88c397fb7eca37dfa0ae4c74afe) returned 50 citing records. After simple title normalization there were 68 distinct title strings. These counts describe a title screen with selective follow-up. They include duplicate versions and book chapters.

I also checked public web, arXiv and GitHub results using the authors' names, Conjectures 10 and 11, Poonen, residue classes at prime powers, roots in short intervals, Chinese remainder codes and the name of the Lean linear forms theorem. This search concerns the main conjecture. The extensions and numerical examples carry no separate priority claim.
