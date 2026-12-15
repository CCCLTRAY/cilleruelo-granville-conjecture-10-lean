import Squares.BGP
import Squares.Second

/-! The sharp relative gap outside the full family of translates and square
multiples of 1 + 24n. At the limiting proportion the implication fails
infinitely often, witnessed by the single progression 1 + 120n. -/
noncomputable section
namespace Squares.Gap
open Filter Topology

/-- The maximum over all positive steps and all integer initial terms. -/
def best (N : ℕ) : ℕ := sSup {m | ∃ (q : ℕ) (a : ℤ), 0 < q ∧ Q N q a = m}

/-- The maximum after excluding the entire family, including non-winning shifts. -/
def outside (N : ℕ) : ℕ := sSup (Second.restricted N)

theorem best_eventually : ∀ᶠ N in atTop, best N = Q N 24 1 := by
  obtain ⟨B,hB⟩ := bombieri_granville_pintz
  filter_upwards [eventually_ge_atTop B] with N hn
  apply IsGreatest.csSup_eq
  refine ⟨⟨24,1,by decide,by simp⟩, ?_⟩
  rintro m ⟨q,a,hq,rfl⟩
  exact hB N hn q a hq

theorem outside_eq {N : ℕ} (hn : Second.onset ≤ N) :
    outside N = Second.value N := (Second.maximum hn).csSup_eq

private lemma position (i : ℕ) :
    3*(i:ℤ)^2 + 2*i ≤ 8*h i ∧ 8*h i ≤ 3*((i:ℤ)+1)^2 := by
  rcases (show ∃ b, i = 2*b ∨ i = 2*b+1 from ⟨i/2, by omega⟩) with ⟨b,rfl|rfl⟩
  · push_cast
    constructor <;> linarith [h_even b, Int.natCast_nonneg b]
  · push_cast
    constructor <;> linarith [h_odd b, Int.natCast_nonneg b]

private theorem first_bounds {N : ℕ} (hn : 3 ≤ N) :
    0 < (Q N 24 1 : ℝ) ∧
    3*(Q N 24 1 : ℝ)^2 - 4*Q N 24 1 + 1 < 8*N ∧
    8*(N : ℝ) ≤ 3*((Q N 24 1 : ℝ)+1)^2 := by
  obtain ⟨k,hk,lo,hi⟩ := bracket hn
  rw [(windows hk lo hi 0).2.2]
  have a := (position k).1.trans_lt (mul_lt_mul_of_pos_left lo (by norm_num : (0:ℤ)<8))
  have b := (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℤ)≤8)).trans (position _).2
  push_cast at b ⊢
  have u : 3*(k:ℝ)^2 + 2*k < 8*N := by exact_mod_cast a
  have v : 8*(N:ℝ) ≤ 3*((k:ℝ)+1+1)^2 := by exact_mod_cast b
  exact ⟨by positivity,by linarith,v⟩

theorem first_error {N : ℕ} (hn : 3 ≤ N) :
    |(Q N 24 1 : ℝ) - Real.sqrt (8/3) * Real.sqrt N| ≤ 1 := by
  obtain ⟨hp,hl,hu⟩ := first_bounds hn
  let x := Real.sqrt (8/3) * Real.sqrt N
  have hx : 0 ≤ x := by unfold x; positivity
  have eq : 3*x^2 = 8*N := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  change |(Q N 24 1 : ℝ) - x| ≤ 1
  rw [abs_le]
  constructor <;> nlinarith

private lemma scaled {f : ℕ → ℕ} {c : ℝ}
    (he : ∀ᶠ N in atTop, |(f N : ℝ) - c * Real.sqrt N| ≤ 1) :
    Tendsto (fun N : ℕ => (f N : ℝ) / Real.sqrt N) atTop (𝓝 c) := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [he, eventually_gt_atTop 0] with N hb hn
  have h : 0 < Real.sqrt N := by positivity
  change dist ((f N : ℝ) / Real.sqrt N) c ≤ (Real.sqrt N)⁻¹
  rw [Real.dist_eq, div_sub' h.ne', mul_comm _ c, abs_div, abs_of_pos h, ← one_div]
  exact div_le_div_of_nonneg_right hb h.le

/-- Ratio of the two genuine maxima. -/
theorem ratio_limit :
    Tendsto (fun N => (outside N : ℝ) / best N) atTop (𝓝 (2 / Real.sqrt 5)) := by
  have a : Tendsto (fun N : ℕ => (best N : ℝ) / Real.sqrt N)
      atTop (𝓝 (Real.sqrt (8/3))) := by
    apply scaled
    filter_upwards [best_eventually, eventually_ge_atTop 3] with N he hn
    rw [he]
    exact first_error hn
  have b : Tendsto (fun N : ℕ => (outside N : ℝ) / Real.sqrt N)
      atTop (𝓝 (16 / Real.sqrt 120)) := by
    apply scaled
    filter_upwards [eventually_ge_atTop Second.onset] with N hn
    rw [outside_eq hn]
    exact (Second.exact.1 N hn).2.1
  have u := b.div a (by positivity)
  have e : 16 / Real.sqrt 120 / Real.sqrt (8/3) = 2 / Real.sqrt 5 := by
    rw [div_div, ← Real.sqrt_mul (by norm_num), show (120:ℝ)*(8/3) = 8^2*5 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  rw [e] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact div_div_div_cancel_right₀ (by positivity : Real.sqrt N ≠ 0) _ _

/-- One step past the square (30s + 1)^2 in 1 + 120n. -/
def jump (s : ℕ) : ℕ := (15*s^2+s)/2 + 1

private lemma jump_eq (s : ℕ) :
    (jump s : ℤ) = Second.H 1 (4*s) + 1 ∧
    2*(jump s : ℝ) = 15*(s:ℝ)^2+s+2 := by
  have a := Second.identity (show Second.Base 1 from Or.inl rfl) (4*s)
  norm_num [Second.u, show 4*s/4 = s by omega, show 4*s%4 = 0 by omega] at a
  have e : 2*Second.H 1 (4*s) = 15*(s:ℤ)^2+s := by linarith
  have j : (jump s : ℤ) = Second.H 1 (4*s) + 1 := by
    unfold jump
    have e' : 2*Second.H 1 (4*s) = ((15*s^2+s : ℕ):ℤ) := by exact_mod_cast e
    omega
  have k : 2*(jump s : ℤ) = 15*(s:ℤ)^2+s+2 := by linarith
  exact ⟨j,by exact_mod_cast k⟩

private lemma jump_ge (s : ℕ) : s ≤ jump s := by
  unfold jump
  have : s ≤ s^2 := Nat.le_self_pow (by decide : 2 ≠ 0) s
  omega

/-- Even strict inequality at the limiting constant occurs outside the family. -/
theorem jump_strict {s : ℕ} (hs : 3 ≤ s) :
    2 / Real.sqrt 5 * (Q (jump s) 24 1 : ℝ) < Q (jump s) 120 1 := by
  obtain ⟨j,k⟩ := jump_eq s
  have lo : 4*s+1 ≤ Q (jump s) 120 1 :=
    (Second.at_zero (show Second.Base 1 from Or.inl rfl)).mpr (by omega)
  have h : (3:ℝ) ≤ s := by exact_mod_cast hs
  let q : ℝ := Q (jump s) 24 1
  have a : 3*q^2-4*q+1 < 8*jump s := (first_bounds (hs.trans (jump_ge s))).2.1
  have b : q ≤ 5*s := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he.le)
      (show 0 ≤ 3*q+15*s-4 by linarith)]
  have m : 4*q^2 < 5*(4*(s:ℝ)+1)^2 := by linarith
  have u : 2 / Real.sqrt 5 * q < 4*(s:ℝ)+1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    apply (sq_lt_sq₀ (by unfold q; positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact u.trans_le (by exact_mod_cast lo)

theorem endpoint :
    {N : ℕ | 2 / Real.sqrt 5 * (best N : ℝ) < Q N 120 1}.Infinite := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp best_eventually
  apply Set.infinite_of_forall_exists_gt
  intro b
  let s := max (max 3 B) (b+1)
  have hn : B ≤ jump s := (show B ≤ s by unfold s; omega).trans (jump_ge s)
  refine ⟨jump s,?_,(show b < s by unfold s; omega).trans_le (jump_ge s)⟩
  change 2 / Real.sqrt 5 * (best (jump s) : ℝ) < Q (jump s) 120 1
  rw [hB _ hn]
  exact jump_strict (by unfold s; omega)

/-- A strict proportion forces membership for all sufficiently large lengths
exactly when it exceeds 2 / sqrt 5. -/
theorem threshold_iff (c : ℝ) :
    (∃ B : ℕ, ∀ N ≥ B, ∀ (q : ℕ) (a : ℤ), 0 < q →
      c * (best N : ℝ) < Q N q a → Family q a) ↔ 2 / Real.sqrt 5 < c := by
  constructor
  · rintro ⟨B,hB⟩
    by_contra! hc
    obtain ⟨N,he,hn⟩ := endpoint.exists_gt B
    exact Second.outside120 1 (hB N hn.le 120 1 (by decide)
      ((mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ best N)).trans_lt he))
  · intro hc
    apply eventually_atTop.mp
    filter_upwards [ratio_limit.eventually_lt_const hc, best_eventually,
      eventually_ge_atTop Second.onset, eventually_ge_atTop 3] with N hr he hn ht
    have hp : 0 < (best N : ℝ) := by rw [he]; exact (first_bounds ht).1
    have hu := (div_lt_iff₀ hp).mp hr
    intro q a hq h
    by_contra hf
    have hb : Q N q a ≤ outside N := by
      rw [outside_eq hn]
      exact (Second.classification hn q a hq hf).1
    exact (hu.trans h).not_ge (by exact_mod_cast hb)

#print axioms ratio_limit
#print axioms endpoint
#print axioms threshold_iff
end Squares.Gap
