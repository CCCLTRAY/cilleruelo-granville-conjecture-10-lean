import Squares.SecondReduction
import Squares.Threshold

/-! The exact maximum outside the full family of translates and square
multiples of 1 + 24n. The only non-elementary input is the two-list bound. -/
noncomputable section
namespace Squares.Second

/-- All counts under the exclusion in Theorem 3. -/
def restricted (N : ℕ) : Set ℕ :=
  {j | ∃ (q : ℕ) (a : ℤ), 0 < q ∧ ¬ Family q a ∧ Q N q a = j}

/-- A sufficient starting length in terms of the optimal two-list constant. -/
def onset : ℕ := max (2^72) (4 * Moments.N10 2 (1/4)^2)

private theorem height : Height 2 1 (2 * Moments.N10 2 (1/4)) := by
  intro N q a hq hc high
  have hN : 0 < N := by have := count_le_length N q a; omega
  rw [one_mul]
  by_contra! he
  have huge : EitherLarge 1 N q a := by
    left
    rw [show (1:ℝ)+1 = ↑(2:ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast he
  have ht := upper_aux (by norm_num : (0:ℝ)<1)
    (show Q N q a ∈ counts false 1 from ⟨N,q,a,hN,hq,hc,huge,rfl⟩)
  rw [show (2:ℝ)+2*1 = 4 by norm_num] at ht
  exact high.not_ge ht

theorem classification {N : ℕ} (hn : onset ≤ N) (q : ℕ) (a : ℤ)
    (hq : 0 < q) (hf : ¬ Family q a) :
    Q N q a ≤ value N ∧ (Q N q a = value N ↔ Winner N q a) := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  exact exact_of_height h1 (by rw [mul_pow]; exact h2) height q a hq hf

/-- Both unshifted counts differ from the common leading term by at most one. -/
theorem error_one {N : ℕ} (hn : 0 < N) {c : ℤ} (hc : Base c) :
    |(Q N 120 c : ℝ) - 16 / Real.sqrt 120 * Real.sqrt N| ≤ 1 := by
  let y := 16 / Real.sqrt 120 * Real.sqrt N
  have hy : 0 ≤ y := by unfold y; positivity
  have ey : 15*y^2 = 32*N := by
    unfold y
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨hl,hu⟩ := close hc hn
  have hp : 1 ≤ Q N 120 c := (at_zero (k:=0) hc).mpr (by rw [(first hc).1]; omega)
  have a : 15*((Q N 120 c:ℝ) - 1)^2 < 32*N := by
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp]
    exact_mod_cast hl
  have b : (32:ℝ)*N ≤ 15*((Q N 120 c:ℝ) + 1)^2 := by exact_mod_cast hu
  change |(Q N 120 c : ℝ) - y| ≤ 1
  rw [abs_le]
  constructor
  · nlinarith [Nat.cast_nonneg (α:=ℝ) (Q N 120 c)]
  · nlinarith

theorem maximum {N : ℕ} (hn : onset ≤ N) : IsGreatest (restricted N) (value N) := by
  obtain ⟨c,_,e⟩ := value_attained N
  refine ⟨⟨120,c,by decide,outside120 _,by simpa using e⟩,?_⟩
  rintro j ⟨q,a,hq,hf,rfl⟩
  exact (classification hn q a hq hf).1

theorem infinitely_often :
    {N : ℕ | onset ≤ N ∧ Q N 120 49 < Q N 120 1}.Infinite ∧
    {N : ℕ | onset ≤ N ∧ Q N 120 1 < Q N 120 49}.Infinite := by
  constructor
  · apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨N,hn,h⟩ := (alternate (max b onset)).1
    exact ⟨N,⟨by omega,h⟩,by omega⟩
  · apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨N,hn,h⟩ := (alternate (max b onset)).2
    exact ⟨N,⟨by omega,h⟩,by omega⟩

/-- Theorem 3, with the numerical error and the sufficient onset in Section 4.
The last equivalence has no admissibility hypothesis on the pair. -/
theorem exact :
    (∀ N ≥ onset, IsGreatest (restricted N) (value N) ∧
      |(value N : ℝ) - 16 / Real.sqrt 120 * Real.sqrt N| ≤ 1 ∧
      ∀ (q : ℕ) (a : ℤ), (0 < q ∧ ¬ Family q a ∧ Q N q a = value N ↔ Winner N q a)) ∧
    {N : ℕ | onset ≤ N ∧ Q N 120 49 < Q N 120 1}.Infinite ∧
    {N : ℕ | onset ≤ N ∧ Q N 120 1 < Q N 120 49}.Infinite := by
  refine ⟨?_,infinitely_often⟩
  intro N hn
  have hl : 2^72 ≤ N := (max_le_iff.mp hn).1
  obtain ⟨c,hc,e⟩ := value_attained N
  refine ⟨maximum hn, by rw [← e]; exact error_one (by omega : 0 < N) hc, ?_⟩
  intro q a
  constructor
  · rintro ⟨hq,hf,h⟩
    exact (classification hn q a hq hf).2.mp h
  · intro h
    obtain ⟨hq,hf⟩ := winner_outside h
    exact ⟨hq,hf,(classification hn q a hq hf).2.mpr h⟩

#print axioms exact
end Squares.Second
