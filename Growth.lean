import PolynomialLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Moments
open Finset Filter Topology
variable {n d r : ℕ} {ε : ℝ}

/-- An elementary coefficient bound from the binomial theorem at ε. -/
lemma choose_log (he : 0 < ε) {k : ℕ} (hk : k ≤ n) :
    Real.log (n.choose k) ≤ n * ε + k * Real.log (1/ε) := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have h : ε ^ k * (n.choose k : ℝ) ≤ (ε + 1) ^ n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact single_le_sum (f := fun j => ε ^ j * (n.choose j : ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hu := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hc.ne', Real.log_pow, Real.log_pow] at hu
  have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < ε + 1 by positivity)) (Nat.cast_nonneg (α := ℝ) n)
  rw [one_div, Real.log_inv]
  linarith only [hu, h1]

lemma boxes_log (hd : 0 < d) (he : 0 < ε) (hr : r ≤ n) :
    Real.log (boxes n d r) ≤
      r * (Real.log d + n * ε) + ((r : ℝ) * (r+1) / 2) * Real.log (1/ε) := by
  have h (j : ℕ) (hj : j ∈ range r) :
      Real.log (↑((d - 1) * n.choose (j+1) + 1) : ℝ) ≤
        (Real.log d + n * ε) + ↑(j+1 : ℕ) * Real.log (1/ε) := by
    have hj' : j+1 ≤ n := (mem_range.mp hj).trans_le hr
    have hC := Nat.choose_pos hj'
    have h1 : (d - 1) * n.choose (j+1) + 1 ≤ d * n.choose (j+1) := by
      nth_rw 2 [← Nat.sub_add_cancel (show 1 ≤ d from hd)]
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left hC _
    have h2 := Real.log_le_log (by positivity) (Nat.cast_le.mpr h1 : (_ : ℝ) ≤ _)
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h2
    linarith only [h2, choose_log he hj']
  have hsum (t : ℕ) :
      (∑ j ∈ range t, (↑(j+1 : ℕ) : ℝ)) = (t : ℝ) * (t+1) / 2 := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [boxes, Nat.cast_prod, Real.log_prod (by intros; positivity)]
  have hs := sum_le_sum h
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, hsum] at hs
  exact hs

lemma count_log {N : ℕ} (hd : 0 < d) (he : 0 < ε) (hr : r ≤ n)
    (h : d ^ n ≤ boxes n d r * N) :
    n * Real.log (d : ℝ) ≤ r * (Real.log d + n * ε) +
      ((r : ℝ) * (r+1) / 2) * Real.log (1/ε) + Real.log N := by
  have hp := (pow_pos hd n).trans_le h
  have hb : 0 < boxes n d r := Nat.pos_of_mul_pos_right hp
  have hN : 0 < N := Nat.pos_of_mul_pos_left hp
  have h' := Real.log_le_log (by positivity) (Nat.cast_le.mpr h : (_ : ℝ) ≤ _)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h'
  exact h'.trans (add_le_add_left (boxes_log hd he hr) _)

def errorBound (D ε : ℝ) : ℝ :=
  let L := Real.log (1/ε)
  let x := ε * L
  (D - x - ε*x) * D - ε * D^2 - D^2 / L - (D^2 + D*x) / 2

/-- Eliminate the two floors using only one-sided estimates. -/
private lemma scaled {D L r n Z : ℝ}
    (hD : 0 < D) (hL : 0 < L) (he : 0 < ε) (hr : 0 ≤ r)
    (hu : r * (ε * L) ≤ D) (hl : D < (r+1) * (ε * L))
    (hv : n * ε ≤ r) (hw : r < (n+1)*ε)
    (hz : n * D ≤ r * (D + n * ε) + r * (r+1) / 2 * L + Z) :
    (D - ε*L - ε*(ε*L))*D - ε*D^2 - D^2/L - (D^2 + D*(ε*L))/2 ≤ ε^2 * L * Z := by
  have hx := mul_pos he hL
  have hr2 := pow_le_pow_left₀ (show 0 ≤ r * (ε*L) by positivity) hu 2
  have h1 := mul_le_mul_of_nonneg_right hw.le hx.le
  have h2 : (D - ε*L - ε*(ε*L))*D ≤ ε^2 * L * (n * D) := by
    have h : D - ε*L - ε*(ε*L) ≤ ε^2 * L * n := by linarith only [h1, hl]
    rw [← mul_assoc (ε^2 * L) n D]
    exact mul_le_mul_of_nonneg_right h hD.le
  have h3 : ε^2 * L * (r * D) ≤ ε * D^2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (mul_pos he hD).le]
  have h4 : ε^2 * L * (r * (n * ε)) ≤ D^2/L := by
    rw [le_div_iff₀ hL]
    have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ (ε*L)^2 * r by positivity)
    linarith only [hr2, h]
  have h5 : ε^2 * L * (r * (r+1) / 2 * L) ≤ (D^2 + D*(ε*L))/2 := by
    linarith only [hr2, mul_le_mul_of_nonneg_right hu hx.le]
  have h6 := mul_le_mul_of_nonneg_left hz (show 0 ≤ ε^2*L by positivity)
  linarith only [h2, h3, h4, h5, h6]

lemma error_tendsto (D : ℝ) :
    Tendsto (errorBound D) (𝓝[>] 0) (𝓝 (D^2/2)) := by
  have hL : Tendsto (fun ε : ℝ => Real.log (1/ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hx : Tendsto (fun ε : ℝ => ε * Real.log (1/ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [one_div, Real.log_inv, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 by norm_num)).neg
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hc : Tendsto (fun _ : ℝ => D) (𝓝[>] 0) (𝓝 D) := tendsto_const_nhds
  have hc2 := hc.pow 2
  have h := ((((((hc.sub hx).sub (he.mul hx)).mul hc).sub (he.mul hc2)).sub
    (hc2.div_atTop hL)).sub ((hc2.add (hc.mul hx)).div_const 2))
  convert h using 2
  · rfl
  · ring

lemma parameters (hd : 2 ≤ d) {c : ℝ} (hc : c < (Real.log d)^2/2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ∃ (n r : ℕ), 0 < n ∧ n * ε < (r : ℝ) + 1 ∧
      ∀ N : ℕ, d ^ n ≤ boxes n d r * N →
        c < ε^2 * Real.log (1/ε) * Real.log N := by
  let D := Real.log (d : ℝ)
  have hD : 0 < D := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hx : Tendsto (fun ε : ℝ => ε * Real.log (1/ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [one_div, Real.log_inv, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 1 by norm_num)).neg
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, he.eventually_lt_const zero_lt_one,
    hx.eventually_lt_const hD, (error_tendsto D).eventually_const_lt hc] with ε he h1 h2 h3
  change 0 < ε at he
  let L := Real.log (1/ε)
  have hL : 0 < L := Real.log_pos (by rwa [one_lt_div he])
  let r := ⌊D / (ε * L)⌋₊
  let n := ⌊(r : ℝ) / ε⌋₊
  have hr : 0 < r := Nat.floor_pos.mpr ((one_le_div (mul_pos he hL)).mpr h2.le)
  have hrn : r ≤ n := Nat.le_floor ((le_div_iff₀ he).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg _) h1.le))
  have hv : n * ε ≤ r := (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  refine ⟨he, n, r, hr.trans_le hrn, hv.trans_lt (lt_add_one _), ?_⟩
  intro N hN
  refine h3.trans_le ?_
  apply scaled hD hL he (Nat.cast_nonneg r) _ _ hv _
    (count_log (by omega) he hrn hN)
  · exact (le_div_iff₀ (mul_pos he hL)).mp (Nat.floor_le (by positivity))
  · exact (div_lt_iff₀ (mul_pos he hL)).mp (Nat.lt_floor_add_one _)
  · exact (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)

/-- The leading constant in the lower estimate, in eventual form.
For each sufficiently small ε this works beyond every modulus threshold B. -/
theorem growth_10 (hd : 2 ≤ d) {c : ℝ} (hc : c < (Real.log d)^2/2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ B : ℕ, ∃ (m : ℕ) (S : Finset ℕ), B < m ∧ Squarefree m ∧
      (∀ x ∈ S, (x : ℝ) < (m : ℝ) ^ (1-ε)) ∧
      (∀ p : ℕ, p.Prime → p ∣ m →
        (S.image fun x => x % (p ^ m.factorization p)).card ≤ d) ∧
      c < ε^2 * Real.log (1/ε) * Real.log S.card := by
  filter_upwards [parameters hd hc] with ε h
  obtain ⟨he, n, r, hn, hex, hb⟩ := h
  intro B
  obtain ⟨m, S, hm, hsq, hS, hf, hcard⟩ := lower_bound_10 hn (show 0 < d by omega) he hex B
  exact ⟨m, S, hm, hsq, hS, hf, hb _ hcard⟩

open Polynomial in
/-- The same lower estimate holds for split monic polynomials, with the
discriminant prime to the modulus. -/
theorem growth_11 (hd : 2 ≤ d) {c : ℝ} (hc : c < (Real.log d)^2/2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ B : ℕ, ∃ (m : ℕ) (f : ℤ[X]), B < m ∧ Squarefree m ∧
      f.Monic ∧ f.natDegree = d ∧ (∃ u : Fin d → ℤ, f = ∏ i, (X - C (u i))) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ f.discr) ∧
      c < ε^2 * Real.log (1/ε) * Real.log
        ((range ⌈(m : ℝ) ^ (1-ε)⌉₊).filter fun x : ℕ => (m : ℤ) ∣ f.eval (x : ℤ)).card := by
  filter_upwards [parameters hd hc] with ε h
  obtain ⟨he, n, r, hn, hex, hb⟩ := h
  intro B
  obtain ⟨m, f, hm, hsq, hf, hdeg, hs, hg, hcard⟩ := lower_bound_11 hn
    (show 0 < d by omega) he hex B
  exact ⟨m, f, hm, hsq, hf, hdeg, hs, hg, hb _ hcard⟩

#print axioms growth_10
#print axioms growth_11
end Moments
