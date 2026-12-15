import Squares.Lists
import Squares.RootBounds
import Mathlib.Tactic.FieldSimp

/-! Large primitive coefficients force the set of nonnegative square roots
into a short interval. No global Diophantine input is used in this file. -/
namespace Squares
open Finset

def EitherLarge (δ : ℝ) (N q : ℕ) (a : ℤ) : Prop :=
  (N : ℝ) ^ (1+δ) < q ∨ (N : ℝ) ^ (2+δ) < |(a : ℝ)|

def BothLarge (δ : ℝ) (N q : ℕ) (a : ℤ) : Prop :=
  (N : ℝ) ^ (1+δ) < q ∧ (N : ℝ) ^ (2+δ) < (a : ℝ)

private lemma diameter {N q a x y δ : ℝ}
    (hn : 0 < N) (hq : 0 < q) (hd : 0 < δ)
    (h : N ^ (1+δ) < q ∨ N ^ (2+δ) < |a|)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hl : a ≤ x^2) (hu : y^2 < a+q*N) :
    y-x < q ^ (1-δ/(2+2*δ)) := by
  have w : y^2-x^2 < q*N := by linarith
  by_cases hs : N ^ (1+δ) < q
  · have t := Real.rpow_lt_rpow (Real.rpow_nonneg hn.le _) hs
      (by positivity : 0 < 1 / (1+δ))
    rw [← Real.rpow_mul hn.le, mul_one_div_cancel (by positivity : 1+δ ≠ 0),
      Real.rpow_one] at t
    by_contra! he
    have b := pow_le_pow_left₀ (Real.rpow_nonneg hq.le _) he 2
    rw [← Real.rpow_mul_natCast hq.le,
      show (1-δ/(2+2*δ))*(↑(2:ℕ) : ℝ) = 1+1/(1+δ) by push_cast; field_simp; ring,
      Real.rpow_add hq, Real.rpow_one] at b
    nlinarith [mul_lt_mul_of_pos_left t hq,mul_nonneg hx (sub_nonneg.mpr hxy)]
  have hb := h.resolve_left hs
  have hq' := le_of_not_gt hs
  have he : q*N ≤ N ^ (2+δ) := by
    rw [show (2:ℝ)+δ = 1+δ+1 by ring, Real.rpow_add hn, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right hq' hn.le
  rw [abs_of_pos (show 0 < a by
    rcases le_or_gt a 0 with ha|ha
    · rw [abs_of_nonpos ha] at hb; nlinarith [sq_nonneg y]
    · exact ha)] at hb
  have ht : N * q ^ (δ/(2+2*δ)) ≤ x := by
    have hi := Real.rpow_le_rpow hq.le hq' (by positivity : 0 ≤ δ/(2+2*δ))
    rw [← Real.rpow_mul hn.le,show (1+δ)*(δ/(2+2*δ)) = δ/2 by field_simp] at hi
    refine (mul_le_mul_of_nonneg_left hi hn.le).trans ?_
    have hj : (N*N^(δ/2))^2 = N^(2+δ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn.le, Real.rpow_add hn]
      norm_num
    nlinarith
  rw [Real.rpow_sub hq, Real.rpow_one, lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_assoc, mul_comm _ N]
  nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hxy),
    mul_nonneg (hx.trans hxy) (sub_nonneg.mpr hxy)]

private lemma root_list {q : ℕ} {a : ℤ} {S : Finset ℕ} (hq : 0 < q)
    (hc : q.Coprime a.natAbs) (hr : ∀ x ∈ S, (x:ℤ)^2 % q = a % q) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ Two q T := by
  have hb (p : ℕ) : (S.image fun x => x % p ^ q.factorization p).card ≤
      (roots (p^q.factorization p) a).card := by
    have dd := Nat.ordProj_dvd q p
    have hp := Nat.pos_of_dvd_of_pos dd hq
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    rw [Int.natCast_emod, sq, ← Int.mul_emod, ← sq, Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.dvd_iff_emod_eq_zero]
    apply (Int.natCast_dvd_natCast.mpr dd).trans
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
    exact hr x hx
  have hb2 := hb 2
  have hf : (roots (2^q.factorization 2) a).card ≤ 4 := by
    have hu := Nat.Coprime.of_dvd_left (Nat.ordProj_dvd q 2) hc
    cases hh : q.factorization 2 with
    | zero =>
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    | succ k =>
      rw [hh] at hu
      exact binary_roots hu
  obtain ⟨T,hT,ht,hb'⟩ := half (k:=2) (hb2.trans hf)
  refine ⟨T,hT,ht,?_⟩
  intro p hp hd
  by_cases e : p = 2
  · subst p; exact hb'
  refine (card_le_card (image_mono _ hT)).trans ((hb p).trans ?_)
  have he := hp.factorization_pos_of_dvd hq.ne' hd
  have hu := Nat.Coprime.of_dvd_left (Nat.ordProj_dvd q p) hc
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [hk] at hu ⊢
  exact odd_prime_roots hp (by have := hp.two_le; omega) hu

/-- The forward comparison at the full exponent, including negative first terms. -/
theorem forward {N q : ℕ} {a : ℤ} {δ : ℝ} (hd : 0 < δ) (hq : 0 < q)
    (hc : q.Coprime a.natAbs) (h : EitherLarge δ N q a) :
    ∃ S : Finset ℕ, Short (δ/(2+2*δ)) q S ∧ Two q S ∧ Q N q a ≤ 2*S.card := by
  classical
  by_cases hn : (hits N q a).Nonempty
  swap
  · exact ⟨∅, by simp [Short], by simp [Two], by simp [Q,not_nonempty_iff_eq_empty.mp hn]⟩
  have hroot (i) (hi : i ∈ hits N q a) : ∃ x : ℕ, (x:ℤ)^2 = a+q*(i:ℤ) := by
    obtain ⟨z,hz⟩ := (mem_hits.mp hi).2
    exact ⟨z.natAbs, by rw [Int.natAbs_sq,hz]⟩
  choose! f hf using hroot
  let R := (hits N q a).image f
  have he : R.card = Q N q a := by
    apply card_image_of_injOn
    intro i hi j hj hij
    have hh := hf i hi
    rw [hij,hf j hj] at hh
    exact Int.ofNat_inj.mp (mul_left_cancel₀ (by omega : (q:ℤ) ≠ 0) (add_left_cancel hh.symm))
  have hr (x) (hx : x ∈ R) : (x:ℤ)^2 % q = a % q := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [hf i hi,Int.add_mul_emod_self_left]
  obtain ⟨T,hT,ht,htwo⟩ := root_list hq hc hr
  let m := R.min' (hn.image f)
  have hlo (x) (hx : x ∈ T) : m ≤ x := min'_le _ _ (hT hx)
  refine ⟨T.image (fun x => x-m), ?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have aux (t) (ht' : t ∈ R) : (a:ℝ) ≤ (t:ℝ)^2 ∧ (t:ℝ)^2 < (a:ℝ)+q*(N:ℝ) := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht'
      have eq : (f i:ℝ)^2 = (a:ℝ)+q*(i:ℝ) := by exact_mod_cast hf i hi
      rw [eq]
      exact ⟨le_add_of_nonneg_right (by positivity),add_lt_add_right
        (mul_lt_mul_of_pos_left (by exact_mod_cast (mem_hits.mp hi).1) (by positivity)) _⟩
    obtain ⟨j,hj⟩ := hn
    have hp := (mem_hits.mp hj).1
    have : 0 < N := Nat.zero_lt_of_lt hp
    rw [Nat.cast_sub (hlo x hx)]
    exact diameter (by positivity : (0:ℝ) < N) (by positivity : (0:ℝ) < q) hd h
      (by positivity) (by exact_mod_cast hlo x hx) (aux m (min'_mem _ _)).1 (aux x (hT hx)).2
  · intro p hp hpm
    rw [image_image]
    refine (card_image_refine (h:=id) (fun _ h => h) ?_).trans (htwo p hp hpm)
    intro x hx y hy hxy
    change x-m ≡ y-m [MOD p ^ q.factorization p]
    apply Nat.ModEq.add_right_cancel' m
    rw [Nat.sub_add_cancel (hlo x hx),Nat.sub_add_cancel (hlo y hy)]
    exact hxy
  · rw [card_image_of_injOn (by
      intro x hx y hy hxy
      change x-m = y-m at hxy
      have := hlo x hx
      have := hlo y hy
      omega)]
    exact he ▸ ht
end Squares
