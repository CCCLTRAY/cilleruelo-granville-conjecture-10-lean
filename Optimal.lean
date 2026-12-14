import Growth
import CG11
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Growth of the optimal constants

The earlier files give the witnesses without importing the upper bounds.
Here the upper bounds ensure the two suprema over natural numbers are finite.
We use the extended real line for the liminf to allow divergence to +∞.
-/
noncomputable section
namespace Moments
open Filter Topology Polynomial

def counts10 (d : ℕ) (ε : ℝ) : Set ℕ :=
  {k | ∃ (m : ℕ) (S : Finset ℕ), m ≠ 0 ∧
    (∀ x ∈ S, (x : ℝ) < (m : ℝ) ^ (1-ε)) ∧
    (∀ p : ℕ, p.Prime → p ∣ m →
      (S.image fun x => x % (p ^ m.factorization p)).card ≤ d) ∧ k = S.card}

def counts11 (d : ℕ) (ε : ℝ) : Set ℕ :=
  {k | ∃ (m : ℕ) (f : ℤ[X]), m ≠ 0 ∧ f.Monic ∧ f.natDegree = d ∧
    (∀ p : ℕ, p.Prime → p ^ 2 ∣ m → ¬ (p : ℤ) ∣ f.discr) ∧
    k = ((Finset.range ⌈(m : ℝ) ^ (1-ε)⌉₊).filter
      fun x : ℕ => (m : ℤ) ∣ f.eval (x : ℤ)).card}

def N10 (d : ℕ) (ε : ℝ) : ℕ := sSup (counts10 d ε)
def N11 (d : ℕ) (ε : ℝ) : ℕ := sSup (counts11 d ε)

variable {d : ℕ} {ε : ℝ}

theorem bounded10 (d : ℕ) (he : 0 < ε) : BddAbove (counts10 d ε) := by
  obtain ⟨N, hN⟩ := CG10.cilleruelo_granville_10 d ε he
  refine ⟨N, ?_⟩
  rintro k ⟨m, S, hm, hs, hf, rfl⟩
  exact hN m hm S hs hf

theorem bounded11 (hd : 2 ≤ d) (he : 0 < ε) : BddAbove (counts11 d ε) := by
  obtain ⟨N, hN⟩ := CG11.cilleruelo_granville_11 d hd ε he
  refine ⟨N, ?_⟩
  rintro k ⟨m, f, hm, hf, hdeg, hg, rfl⟩
  exact hN m hm f hf hdeg hg

private theorem lower (hd : 2 ≤ d) (N : ℝ → ℕ)
    (hN : ∀ ε : ℝ, 0 < ε → ∀ n r : ℕ, 0 < n → n * ε < (r : ℝ) + 1 →
      d ^ n ≤ boxes n d r * N ε) :
    (↑((Real.log d)^2/2 : ℝ) : EReal) ≤
      liminf (fun ε : ℝ => (↑(ε^2 * Real.log (1/ε) * Real.log (N ε)) : EReal)) (𝓝[>] 0) := by
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  apply hc.not_ge
  refine le_liminf_of_le (h := ?_)
  filter_upwards [parameters hd (EReal.coe_lt_coe_iff.mp hc')] with ε he
  obtain ⟨hp, n, r, hn, hex, hb⟩ := he
  exact EReal.coe_le_coe (hb _ (hN ε hp n r hn hex)).le

/-- Formula (2) for the optimal constant of Conjecture 10. -/
theorem liminf_10 (hd : 2 ≤ d) :
    (↑((Real.log d)^2/2 : ℝ) : EReal) ≤
      liminf (fun ε : ℝ => (↑(ε^2 * Real.log (1/ε) * Real.log (N10 d ε)) : EReal)) (𝓝[>] 0) := by
  apply lower hd
  intro ε he n r hn hex
  obtain ⟨m, S, hm, _, hs, hf, hb⟩ := lower_bound_10 hn (show 0 < d by omega) he hex 0
  exact hb.trans (Nat.mul_le_mul_left _ (le_csSup (bounded10 d he)
    ⟨m, S, hm.ne', hs, hf, rfl⟩))

/-- Formula (2) for the optimal constant of Conjecture 11. -/
theorem liminf_11 (hd : 2 ≤ d) :
    (↑((Real.log d)^2/2 : ℝ) : EReal) ≤
      liminf (fun ε : ℝ => (↑(ε^2 * Real.log (1/ε) * Real.log (N11 d ε)) : EReal)) (𝓝[>] 0) := by
  apply lower hd
  intro ε he n r hn hex
  obtain ⟨m, f, hm, _, hf, hdeg, _, hg, hb⟩ := lower_bound_11 hn (show 0 < d by omega) he hex 0
  exact hb.trans (Nat.mul_le_mul_left _ (le_csSup (bounded11 hd he)
    ⟨m, f, hm.ne', hf, hdeg, fun p hp h => hg p hp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h),
      rfl⟩))

#print axioms liminf_10
#print axioms liminf_11
end Moments
