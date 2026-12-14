import LowerBound
import CG11Local
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Int.ModEq

namespace Moments
open Polynomial Finset
variable {n d r A R : ℕ} {ε : ℝ}

/-- The converse discriminant criterion, including a possible drop in the
degree of the derivative after reduction. -/
theorem discr_good {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hs : (f.map (Int.castRingHom (ZMod p))).Separable) :
    ¬ (p : ℤ) ∣ f.discr := by
  let : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let F := f.map φ
  have hu : F.Monic := hf.map φ
  have hr : F.resultant F.derivative F.natDegree (F.natDegree - 1) ≠ 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_derivative_le F)
    rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl, ← leadingCoeff,
        hu.leadingCoeff, one_pow, one_mul]
    exact resultant_ne_zero _ _ hs
  intro h
  apply hr
  have hz : φ f.discr = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  unfold F
  rw [hf.natDegree_map, derivative_map, resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), map_mul, hz, mul_zero]

def target (n A R z : ℕ) (s : Fin d) : ℤ :=
    (value A R (fun _ : Fin n => s) 0 : ℤ) - z

noncomputable def witnessPoly (n d A R z : ℕ) : ℤ[X] :=
  ∏ s : Fin d, (X - C (target n A R z s))

lemma poly_monic (n d A R z : ℕ) : (witnessPoly n d A R z).Monic :=
  monic_prod_X_sub_C _ _

lemma poly_degree (n d A R z : ℕ) : (witnessPoly n d A R z).natDegree = d := by
  rw [witnessPoly, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

variable (hc : ∀ i, (moduli n A R i).Coprime (cofactor A R i))

include hc in
lemma poly_root (z : ℕ) (a : Word n d) (ha : z ≤ value A R a 0) :
    (modulus n A R : ℤ) ∣ (witnessPoly n d A R z).eval ((value A R a 0 - z : ℕ) : ℤ) := by
  rw [modulus, Nat.cast_prod, Nat.cast_sub ha]
  apply prod_dvd_of_coprime
  · intro i _ j _ hij
    have h : moduli n A R j ∣ cofactor A R i :=
      dvd_prod_of_mem _ (mem_erase.mpr ⟨hij.symm, mem_univ _⟩)
    exact (Nat.Coprime.of_dvd_right h (hc i)).isCoprime
  · intro i _
    rw [witnessPoly, eval_prod]
    refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ (a i)))
    rw [eval_sub, eval_X, eval_C, target, sub_sub_sub_cancel_right]
    exact ((value_mod A R (fun _ => a i) i).trans (value_mod A R a i).symm).dvd

include hc in
lemma poly_discr (z : ℕ) (hd : 0 < d) {p : ℕ} (hp : p.Prime)
    (hpm : p ∣ modulus n A R) (hpd : d < p) :
    ¬ (p : ℤ) ∣ (witnessPoly n d A R z).discr := by
  let : Fact p.Prime := ⟨hp⟩
  apply discr_good (poly_monic _ _ _ _ _) (by rwa [poly_degree]) hp
  rw [witnessPoly, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  apply separable_prod_X_sub_C_iff.mpr
  obtain ⟨i, hi⟩ := prime_block hp hpm
  intro s t h
  simp only [Int.coe_castRingHom, target, Int.cast_sub, Int.cast_natCast,
    sub_left_inj] at h
  have h1 := (ZMod.natCast_eq_natCast_iff _ _ p).mp h
  have h2 := ((value_mod A R (fun _ => s) i).of_dvd hi).symm.trans
    (h1.trans ((value_mod A R (fun _ => t) i).of_dvd hi))
  have h3 := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.of_dvd_left hi (hc i)) h2
  exact Fin.ext (h3.eq_of_lt_of_lt (s.isLt.trans hpd) (t.isLt.trans hpd))

/-- Exact lower bound in the literal interval of Conjecture 11. All primes
dividing m avoid the discriminant, even those occurring to exponent one. -/
theorem lower_bound_11 (hn : 0 < n) (hd : 0 < d) (he : 0 < ε)
    (hex : n * ε < (r : ℝ) + 1) (B : ℕ) :
    ∃ (m : ℕ) (f : ℤ[X]), B < m ∧ Squarefree m ∧ f.Monic ∧ f.natDegree = d ∧
      (∃ u : Fin d → ℤ, f = ∏ i, (X - C (u i))) ∧
      (∀ p : ℕ, p.Prime → p ∣ m → ¬ (p : ℤ) ∣ f.discr) ∧
      d ^ n ≤ boxes n d r *
        ((range ⌈(m : ℝ) ^ (1 - ε)⌉₊).filter fun x : ℕ => (m : ℤ) ∣ f.eval (x : ℤ)).card := by
  obtain ⟨A, R, z, T, hm, hsq, _, hcop, hp, hz, hs, hb⟩ := witnesses hn hd he hex B
  refine ⟨_, witnessPoly n d A R z, hm, hsq, poly_monic _ _ _ _ _, poly_degree _ _ _ _ _,
    ⟨target n A R z, rfl⟩, fun p h hpm => poly_discr hcop z hd h hpm (hp p h hpm), ?_⟩
  refine hb.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro y hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hs a ha)), poly_root hcop z a (hz a ha)⟩

#print axioms lower_bound_11
end Moments
