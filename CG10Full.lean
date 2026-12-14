import CG10
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

namespace CG10
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

/-- The 2006 Cilleruelo–Granville Conjecture 10, in finite-set form. -/
theorem cilleruelo_granville_10 (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ S : Finset ℕ,
      (∀ x ∈ S, (x : ℝ) < (m : ℝ) ^ (1 - ε)) →
      (∀ p : ℕ, p.Prime → p ∣ m →
          (S.image (fun x => x % (p ^ m.factorization p))).card ≤ d) → S.card ≤ N :=
  conjecture10 uniformFormsBound d ε he

#print axioms OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound
#print axioms cilleruelo_granville_10

/-- The original question for a family of lists of allowed residues. -/
theorem prescribed_residues (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ Ω : ℕ → Finset ℕ,
      (∀ p : ℕ, p.Prime → p ∣ m → (Ω (p ^ m.factorization p)).card ≤ d) →
      (solutions m ε Ω).card ≤ N :=
  lists uniformFormsBound d ε he

#print axioms prescribed_residues

end CG10
