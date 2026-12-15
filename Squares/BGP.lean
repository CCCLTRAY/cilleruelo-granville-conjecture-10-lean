import Squares.Forward
import CG10Full

/-! The unrestricted Bombieri–Granville–Pintz conclusion and every equality case.
The only global input is the proved two-list theorem. -/
namespace Squares

/-- Coefficient control for any fixed exponent loss. -/
theorem near_heights (δ : ℝ) (hd : 0 < δ) :
    ∃ L : ℕ, ∀ (N q : ℕ) (a : ℤ), 0 < q → q.Coprime a.natAbs → L < Q N q a →
      (q:ℝ) ≤ (N:ℝ)^(1+δ) ∧ |(a:ℝ)| ≤ (N:ℝ)^(2+δ) := by
  obtain ⟨C,hC⟩ := CG10.cilleruelo_granville_10 2 (δ/(2+2*δ)) (by positivity)
  refine ⟨2*C,?_⟩
  intro N q a hq hc hL
  have h : ¬EitherLarge δ N q a := by
    intro he
    obtain ⟨S,hb,ht,hS⟩ := forward hd hq hc he
    exact hL.not_ge (hS.trans (Nat.mul_le_mul_left _ (hC q hq.ne' S hb ht)))
  exact ⟨le_of_not_gt (fun t => h (.inl t)),le_of_not_gt (fun t => h (.inr t))⟩

theorem quadratic_height : ∃ L, Height 2 1 L := by
  obtain ⟨L,hL⟩ := near_heights 1 one_pos
  refine ⟨L,?_⟩
  intro N q a hq hc hl
  have h := (hL N q a hq hc hl).1
  rw [show (1:ℝ)+1 = ↑(2:ℕ) by norm_num,Real.rpow_natCast] at h
  rw [one_mul]
  exact_mod_cast h

/-- The exact eventual count, with no restriction on the size of the step. -/
theorem exact_all : ExactOn (fun _ _ => True) := by
  obtain ⟨L,hL⟩ := quadratic_height
  exact exact_of_estimates 1 L (by decide : 2 ≠ 0) (local_estimates _) (fun _ _ _ _ => .inl hL)

/-- The 1992 eventual maximum conjecture. -/
theorem bombieri_granville_pintz : BGP := by
  obtain ⟨N₀,hN⟩ := exact_all
  refine ⟨N₀,?_⟩
  intro N hn q a hq
  obtain ⟨k,-,-,-,e,h⟩ := hN N hn
  rw [e]
  exact (h q a hq trivial).1

#print axioms near_heights
#print axioms exact_all
#print axioms bombieri_granville_pintz
end Squares
