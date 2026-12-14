import CG11Local
import CG10Full

/-!
# Cilleruelo–Granville Conjecture 11 (2006, p. 9)

We take d to be the degree of f, as in the paragraph introducing the conjecture.
The constant is chosen before the polynomial and the modulus.
-/
namespace CG11
open Polynomial

/-- The same constant as in the finite-set form of Conjecture 10 suffices. -/
theorem cilleruelo_granville_11 (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ f : ℤ[X], f.Monic → f.natDegree = d →
      (∀ p : ℕ, p.Prime → p ^ 2 ∣ m → ¬ (p : ℤ) ∣ f.discr) →
      ((Finset.range ⌈(m : ℝ) ^ (1 - ε)⌉₊).filter
        fun x : ℕ => (m : ℤ) ∣ f.eval (x : ℤ)).card ≤ N := by
  obtain ⟨N, hN⟩ := CG10.cilleruelo_granville_10 d ε he
  refine ⟨N, ?_⟩
  intro m hm f hf hdeg hg
  apply hN m hm
  · intro x hx
    exact Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
  · intro p hp hpm
    refine le_trans (few_roots hm hp hpm hf (by omega) (hg p hp) ?_) hdeg.le
    exact fun x hx => (Finset.mem_filter.mp hx).2

#print axioms cilleruelo_granville_11
end CG11
