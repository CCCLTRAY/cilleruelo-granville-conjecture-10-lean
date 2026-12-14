import CG11Local
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Ramified
open Polynomial Finset
variable {K : Type} [NormedField K] [IsUltrametricDist K] {p d e s : ℕ}

lemma root_small {F : K[X]} (hF : F.Monic) (hc : ∀ j, ‖F.coeff j‖ ≤ 1)
    {z : K} (hz : F.eval z = 0) : ‖z‖ ≤ 1 := by
  by_contra! h
  let t (i : ℕ) := F.coeff i * z^i
  have hsum (S : Finset ℕ) (hS : S ⊆ range F.natDegree) :
      ‖∑ i ∈ S, t i‖ < ‖z‖ ^ F.natDegree := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty, norm_zero]; exact pow_pos (by linarith) _
    | @insert i S hi ih =>
      have hi' := mem_range.mp (hS (mem_insert_self i S))
      have ht : ‖t i‖ < ‖z‖ ^ F.natDegree := by
        unfold t
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hc i)).trans_lt
          (pow_lt_pow_right₀ h hi')
      rw [sum_insert hi]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt ht (ih (Subset.trans (subset_insert _ _) hS)))
  rw [eval_eq_sum_range, sum_range_succ, hF.coeff_natDegree, one_mul] at hz
  have hh := hsum _ (Finset.Subset.refl _)
  rw [show ∑ i ∈ range F.natDegree, t i = -(z^F.natDegree) from
    eq_neg_of_add_eq_zero_left hz, norm_neg, norm_pow] at hh
  exact lt_irrefl _ hh

omit [IsUltrametricDist K] in
lemma factorize [IsAlgClosed K] {F : K[X]} (hF : F.Monic) (hd : F.natDegree = d) :
    ∃ u : Fin d → K, F = ∏ i, (X - C (u i)) := by
  classical
  have hs := IsAlgClosed.splits F
  have h : F.roots.toList.length = d := by
    rw [Multiset.length_toList, ← hs.natDegree_eq_card_roots, hd]
  subst d
  suffices h' : ∃ u : Fin F.roots.toList.length → K, F = ∏ i, (X - C (u i)) by
    rwa [h] at h'
  refine ⟨F.roots.toList.get, ?_⟩
  calc
    F = (F.roots.map fun x => X - C x).prod := hs.eq_prod_roots_of_monic hF
    _ = _ := by
      conv_lhs => rw [← Multiset.coe_toList F.roots, Multiset.map_coe, Multiset.prod_coe]
      simpa only [List.ofFn_get] using
        (show (List.map (fun x => X - C x) (List.ofFn F.roots.toList.get)).prod =
          ∏ i, (X - C (F.roots.toList.get i)) by rw [List.map_ofFn, List.prod_ofFn]; rfl)

omit [IsUltrametricDist K] in
lemma deriv_value {F : K[X]} {u : Fin d → K} (h : F = ∏ i, (X - C (u i))) (i : Fin d) :
    ‖F.derivative.eval (u i)‖ = ∏ j ∈ univ.erase i, ‖u i - u j‖ := by
  rw [h, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    eval_prod, norm_prod]

omit [IsUltrametricDist K] in
lemma discr_norm {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {u : Fin d → K} (h : f.map (Int.castRingHom K) = ∏ i, (X - C (u i))) :
    ‖(f.discr : K)‖ = ∏ i, ‖(f.map (Int.castRingHom K)).derivative.eval (u i)‖ := by
  let φ := Int.castRingHom K
  let F := f.map φ
  let G := F.derivative
  let m := F.natDegree - 1
  have hG : G.natDegree ≤ m := natDegree_derivative_le F
  have eq : F.resultant G F.natDegree m = ∏ i, G.eval (u i) := by
    have hf' : ∏ i, (X - C (u i)).leadingCoeff ≠ 0 := by simp
    rw [show F = _ from h, resultant_prod_left _ _ _ _ hf' hG]
    apply prod_congr rfl
    intro i _
    have h1 := resultant_X_sub_C_pow_left (u i) G 1 m hG
    rw [pow_one, pow_one] at h1
    rwa [natDegree_X_sub_C]
  have e' : F.resultant G F.natDegree m = φ ((-1)^
      (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr) := by
    unfold m G F
    rw [hf.natDegree_map, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)]
  rw [e'] at eq
  have hh := congrArg norm eq
  rw [hf.leadingCoeff, mul_one, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_prod] at hh
  exact hh

lemma ultra (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  simpa only [sub_add_sub_cancel] using IsUltrametricDist.norm_add_le_max (x-y) (y-z)

/-- Each derivative contains the factor coming from any specified other root.
This remains valid for repeated roots. -/
lemma derivative_le {F : K[X]} {u : Fin d → K} (h : F = ∏ i, (X - C (u i)))
    (hu : ∀ i, ‖u i‖ ≤ 1) {i j : Fin d} (hij : i ≠ j) :
    ‖F.derivative.eval (u j)‖ ≤ ‖u i - u j‖ := by
  rw [deriv_value h, ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij, mem_univ i⟩), norm_sub_rev (u j)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  have hb (k : Fin d) : ‖u j - u k‖ ≤ 1 := by
    simpa only [sub_zero, zero_sub, norm_neg] using
      (ultra (u j) 0 (u k)).trans
        (max_le (by simpa using hu j) (by simpa using hu k) : _ ≤ (1 : ℝ))
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hb k)).trans (by simp)

/-- For a closest root, distance^d and distance² times the discriminant norm
are bounded by the norm of the value and its square, respectively. -/
lemma nearest {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {u : Fin d → K} (h : f.map (Int.castRingHom K) = ∏ i, (X - C (u i)))
    (x : ℤ) (i : Fin d) (hi : ∀ j, ‖(x : K) - u i‖ ≤ ‖(x : K) - u j‖) :
    ‖(x : K) - u i‖ ^ d ≤ ‖(↑(f.eval x : ℤ) : K)‖ ∧
    ‖(x : K) - u i‖ ^ 2 * ‖(f.discr : K)‖ ≤ ‖(↑(f.eval x : ℤ) : K)‖ ^ 2 := by
  have hu (j : Fin d) : ‖u j‖ ≤ 1 := by
    apply root_small (hf.map (Int.castRingHom K))
    · intro k
      rw [coeff_map]
      exact IsUltrametricDist.norm_intCast_le_one _ _
    · rw [h, ← mul_prod_erase _ _ (mem_univ j)]
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hv : ‖(↑(f.eval x : ℤ) : K)‖ = ∏ j, ‖(x : K) - u j‖ := by
    change ‖(Int.castRingHom K) (f.eval x)‖ = _
    rw [← eval_map_apply, h, eval_prod, norm_prod]
    simp only [Int.coe_castRingHom, eval_sub, eval_X, eval_C]
  rw [hv]
  constructor
  · have hle := prod_le_prod₀ (s := univ) (f := fun _ => ‖(x : K) - u i‖)
      (fun _ _ => norm_nonneg _) (fun j _ => hi j)
    simpa using hle
  · have hdisc : ‖(f.discr : K)‖ ≤ (∏ j ∈ univ.erase i, ‖u i - u j‖)^2 := by
      rw [discr_norm hf hd h, ← mul_prod_erase _ _ (mem_univ i), deriv_value h i, sq]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => norm_nonneg _)
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      exact derivative_le h hu (mem_erase.mp hj).1.symm
    have hj (j : Fin d) : ‖u i - u j‖ ≤ ‖(x : K) - u j‖ := by
      have h' := ultra (u i) x (u j)
      rwa [norm_sub_rev (u i) (x : K), max_eq_right (hi j)] at h'
    have hprod := prod_le_prod₀ (s := univ.erase i)
      (f := fun j => ‖u i - u j‖) (fun _ _ => norm_nonneg _) (fun j _ => hj j)
    rw [← mul_prod_erase _ _ (mem_univ i), mul_pow]
    exact mul_le_mul_of_nonneg_left (hdisc.trans (pow_le_pow_left₀
      (prod_nonneg fun _ _ => norm_nonneg _) hprod _)) (sq_nonneg _)

variable [Fact p.Prime]

lemma padic_dvd (z : ℤ) (k : ℕ) :
    ‖(z : PadicAlgCl p)‖ ≤ (p : ℝ) ^ (-(k : ℤ)) ↔ (p : ℤ) ^ k ∣ z := by
  rw [← Padic.norm_int_le_pow_iff_dvd, ← PadicAlgCl.norm_extends, map_intCast]

lemma padic_strict (z : ℤ) (k : ℕ) :
    ‖(z : PadicAlgCl p)‖ < (p : ℝ) ^ (-(k : ℤ)) ↔ (p : ℤ) ^ (k+1) ∣ z := by
  rw [← Padic.norm_int_le_pow_iff_dvd, Padic.norm_le_pow_iff_norm_lt_pow_add_one,
      ← PadicAlgCl.norm_extends, map_intCast]
  push_cast
  ring_nf

/-- Integer-only form of k < max(e/d, e − vₚ(discr)/2), including discr = 0. -/
def admissible (d e p k : ℕ) (D : ℤ) : Prop :=
  k < e ∧ (k*d < e ∨ ¬ (p : ℤ) ^ (2*(e-k)) ∣ D)

lemma near {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {u : Fin f.natDegree → PadicAlgCl p} (h : f.map (Int.castRingHom (PadicAlgCl p)) =
      ∏ i, (X - C (u i))) (x : ℤ) (hx : (p : ℤ)^e ∣ f.eval x)
    (hg : admissible f.natDegree e p s f.discr) (i : Fin f.natDegree)
    (hi : ∀ j, ‖(x : PadicAlgCl p) - u i‖ ≤ ‖(x : PadicAlgCl p) - u j‖) :
    ‖(x : PadicAlgCl p) - u i‖ < (p : ℝ) ^ (-(s : ℤ)) := by
  by_contra! hn
  have hp : p.Prime := Fact.out
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp'
  have hx' := (padic_dvd (p := p) _ _).mpr hx
  obtain ⟨h1, h2⟩ := nearest hf hd h x i hi
  obtain ⟨hs, hsmall | hdisc⟩ := hg
  · have hle := (pow_le_pow_left₀ (by positivity) hn f.natDegree).trans (h1.trans hx')
    rw [← zpow_natCast, ← zpow_mul] at hle
    apply (zpow_lt_zpow_right₀ hp' _).not_ge hle
    rw [neg_mul, ← Nat.cast_mul]
    exact neg_lt_neg (by exact_mod_cast hsmall)
  · apply hdisc
    apply (padic_dvd (p := p) _ _).mp
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((p : ℝ) ^ (-(s : ℤ))) ^ 2 by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) hn 2) (norm_nonneg _)) ?_
    refine h2.trans ((pow_le_pow_left₀ (norm_nonneg _) hx' 2).trans ?_)
    rw [sq, sq, ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne', ← zpow_add₀ hp0.ne']
    apply le_of_eq
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub hs.le]
    push_cast
    ring

/-- Reduction to a possibly shorter prime power at ramified primes. -/
theorem roots {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (hg : admissible f.natDegree e p s f.discr)
    (a : ℤ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, (p : ℤ)^e ∣ f.eval (a + (x : ℤ))) :
    (S.image fun x => x % p ^ (s+1)).card ≤ f.natDegree := by
  classical
  let K := PadicAlgCl p
  obtain ⟨u, hu⟩ := factorize (hf.map (Int.castRingHom K)) (hf.natDegree_map _)
  let t (x : ℕ) (i : Fin f.natDegree) := ‖((a + (x : ℤ) : ℤ) : K) - u i‖
  have hmin (x : ℕ) : ∃ i, ∀ j, t x i ≤ t x j := by
    obtain ⟨i, _, hi⟩ := exists_min_image univ (t x) ⟨⟨0, hd⟩, mem_univ _⟩
    exact ⟨i, fun j => hi j (mem_univ j)⟩
  choose g hg' using hmin
  have hclose (x : ℕ) (hx : x ∈ S) :
      t x (g x) < (p : ℝ) ^ (-(s : ℤ)) :=
    near hf hd hu _ (hS x hx) hg _ (hg' x)
  let T := S.image fun x => x % p ^ (s+1)
  have hrep : ∀ y : ↥T, ∃ x ∈ S, x % p ^ (s+1) = y.val := fun y => mem_image.mp y.property
  choose z hz heq using hrep
  have hinj : Function.Injective (fun y => g (z y)) := by
    intro y b hyb
    apply Subtype.ext
    rw [← heq, ← heq]
    change z y ≡ z b [MOD p ^ (s+1)]
    rw [Nat.modEq_iff_dvd, Nat.cast_pow, ← padic_strict]
    have h := hclose (z y) (hz y)
    change g (z y) = g (z b) at hyb
    rw [hyb] at h
    unfold t at h
    rw [norm_sub_rev] at h
    have h' := (ultra _ _ _).trans_lt (max_lt (hclose (z b) (hz b)) h)
    simpa [K] using h'
  simpa [T] using Fintype.card_le_of_injective _ hinj

end Ramified
