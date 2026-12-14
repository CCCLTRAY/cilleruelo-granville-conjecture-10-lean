import AgreementForest
import CG10

/-!
# Weighted congruence agreement

The divisor w(x) records the depth claimed by x at every prime. We count
occupied classes separately at each level, then sum with weights log p.
-/
noncomputable section
namespace Agreement
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Gauge hiding height
open Fintype (card)
open scoped NumberField
open CG10
variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Include the original bases to handle primes outside the modulus. -/
abbrev Basis (ι : Type) [LinearOrder ι] := Forest ι ⊕ Lower ι

def pick (b : Basis ι) : Option ι → Option (ι × ι) :=
  match b with
  | .inl f => idx f
  | .inr r => fun i => i.map fun k => (k, r.val k)

def changeBasis (b : Basis ι) : (Matrix (Option ι) (Option ι) ℤ)ˣ :=
  match b with
  | .inl f => frame f
  | .inr r => (lower_unit r).unit⁻¹

lemma recover (x : ι → ℕ) (b : Basis ι) :
    ((changeBasis b).val.map (Int.castRingHom ℚ)).mulVec (vals x ∘ pick b) =
      vals x ∘ idx idF := by
  cases b with
  | inl f => exact relation _ f
  | inr r =>
    let T := (lower_unit r).unit
    let φ := Int.castRingHom ℚ
    have eq : (T.val.map φ).mulVec (vals x ∘ idx idF) = vals x ∘ pick (.inr r) := by
      funext i
      have hh (z : Option ι → ℚ) :
          ((lowerMat r).map φ).mulVec z i =
          if i.map r.val = i then z i else z (i.map r.val) - z i := by
        by_cases h : i.map r.val = i <;>
          simp [Matrix.mulVec, dotProduct, lowerMat, φ, h, sub_mul, ite_mul,
            Finset.sum_sub_distrib]
      rw [show T.val = lowerMat r from rfl, hh]
      cases i with
      | none => rfl
      | some j => by_cases h : r.val j = j <;> simp [vals, idx, idF, pick, a, h]
    change (T⁻¹.val.map φ).mulVec _ = _
    rw [← eq, Matrix.mulVec_mulVec, ← Matrix.map_mul, show T⁻¹.val * T.val = 1 from T.inv_val,
        Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec]

def gain (x : ι → ℕ) (v : Place ℚ) (b : Basis ι) : ℝ :=
    ∑ j, lam (vals x) v (pick b j)

/-- Place contribution of a positive integer. -/
def pay (m : ℕ) (v : Place ℚ) : ℝ := arch v (Real.log m) - Real.log (abv v (m : ℚ))

lemma pay_mean (m : ℕ) : HasMean (pay m) (Real.log m) := by
  unfold pay
  simpa only [sub_zero] using! ((hasMean_arch (P := Place ℚ) (Real.log m)).sub
    (hasMean_log (P := Place ℚ) (m : ℚ)))

lemma pay_inf (m : ℕ) (w : NumberField.InfinitePlace ℚ) : pay m (.inf w) = 0 := by
  rw [pay, arch_eq (Place.isInf_inf w), abv_place, inf_nat, sub_self]

lemma pay_fin (m : ℕ) (u : FinPlace ℚ) :
    pay m (.fin u) = -Real.log (u.abv (m : ℚ)) := by
  rw [pay, arch_eq_zero (Place.not_isInf_fin u), abv_place, Place.abv_fin, zero_sub]

lemma pay_nn (m : ℕ) (u : FinPlace ℚ) : 0 ≤ pay m (.fin u) := by
  rw [pay_fin]
  exact neg_nonneg.mpr (Real.log_nonpos (u.abv.nonneg _) (fin_nat u m))

lemma pay_eq (u : FinPlace ℚ) {m : ℕ} (hm : m ≠ 0) :
    pay m (.fin u) = (m.factorization u.resPrime.val : ℝ) * pay u.resPrime.val (.fin u) := by
  let p := u.resPrime.val
  let q := p ^ m.factorization p
  have hc : ¬p ∣ m / q := Nat.not_dvd_ordCompl u.resPrime.prop hm
  have hu : u.abv ((m / q : ℕ) : ℚ) = 1 := by
    have h1 := (u.abv_eq_one_iff ((m / q : ℕ) : 𝓞 ℚ)).mpr (fun h1 => hc ((u.natCast_mem _).mp h1))
    rwa [show (((m / q : ℕ) : 𝓞 ℚ) : ℚ) = ((m / q : ℕ) : ℚ) from
      map_natCast (algebraMap (𝓞 ℚ) ℚ) _] at h1
  have he : u.abv (m : ℚ) = u.abv (q : ℚ) := by
    have hcast : ((q : ℕ) : ℚ) * ((m / q : ℕ) : ℚ) = m := by
      exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self m p
    rw [← hcast, map_mul, hu, mul_one]
  rw [pay_fin, pay_fin, he]
  unfold q p
  rw [Nat.cast_pow, map_pow, Real.log_pow, mul_neg]

def budget (S : Finset ℕ) (w : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, (mass S w p (m.factorization p) : ℝ) * Real.log p

def charge (S : Finset ℕ) (w : ℕ → ℕ) (m : ℕ) (v : Place ℚ) : ℝ :=
  ∑ p ∈ m.primeFactors, (mass S w p (m.factorization p) : ℝ) * pay p v

lemma charge_mean (S : Finset ℕ) (w : ℕ → ℕ) (m : ℕ) :
    HasMean (charge S w m) (budget S w m) := by
  unfold charge budget
  exact hasMean_sum (f := fun p v => (mass S w p (m.factorization p) : ℝ) * pay p v)
    (fun p _ => (pay_mean p).const_mul _)

lemma depth_gain {x : ι → ℕ} (ha : ∀ i, vals x i ≠ 0)
    (u : FinPlace ℚ) (b : Lower ι) (i : ι) (l : ℕ)
    (hb : l ≠ 0 → b.val i < i ∧ x i ≡ x (b.val i) [MOD u.resPrime.val ^ l]) :
    (l : ℝ) * pay u.resPrime.val (.fin u) ≤
      lam (vals x) (.fin u) (pick (.inr b) (some i)) := by
  by_cases hl : l = 0
  · rw [hl, Nat.cast_zero, zero_mul]
    exact lam_nonneg ha _ _
  obtain ⟨hbi, hmod⟩ := hb hl
  let p := u.resPrime.val
  have hv : u.abv (vals x (pick (.inr b) (some i))) ≤ (u.abv (p : ℚ)) ^ l := by
    obtain ⟨z, hz⟩ := hmod.dvd
    have hit : (x (b.val i) : ℚ) - x i = (p : ℚ) ^ l * z := by
      have h1 : (x (b.val i) : ℤ) - x i = ((p ^ l : ℕ) : ℤ) * z := hz
      exact_mod_cast h1
    simp only [pick, Option.map_some, vals, a, ite_eq_right hbi.ne]
    rw [hit, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) (fin_int u z)
  rw [pay_fin, mul_neg, ← Real.log_pow, lam, max_fin, Real.log_one, zero_sub]
  exact neg_le_neg (Real.log_le_log (u.abv.pos (ha _)) hv)

lemma place_gain {S : Finset ℕ} {w : ℕ → ℕ} {m : ℕ} (hm : m ≠ 0)
    (hw : ∀ y ∈ S, w y ∣ m) {x : ι → ℕ} (hx : ∀ i, x i ∈ S)
    (ha : ∀ i, vals x i ≠ 0) (v : Place ℚ) :
    ∃ b : Basis ι, (∑ i, pay (w (x i)) v) - charge S w m v - pay m v ≤
      gain x v b - localRad (vals x) v := by
  have hn (i : ι) : w (x i) ≠ 0 := ne_zero_of_dvd_ne_zero hm (hw _ (hx i))
  cases v with
  | inf z =>
    refine ⟨.inl idF, ?_⟩
    simp only [charge, pay_inf, mul_zero, Finset.sum_const_zero, sub_zero, localRad_inf]
    exact loss_nn _ ha _ _
  | fin u =>
    let p := u.resPrime.val
    let e := m.factorization p
    let L := pay p (.fin u)
    have hL : 0 ≤ L := pay_nn _ _
    have ht (i : ι) : (w (x i)).factorization p ≤ e :=
      (Nat.factorization_le_iff_dvd (hn i) hm).mpr (hw _ (hx i)) p
    have hsum : (∑ i, pay (w (x i)) (.fin u)) =
        (↑(∑ i, (w (x i)).factorization p) : ℝ) * L := by
      rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => pay_eq u (hn i)
    have hc (q : ℕ) (_ : q ∈ m.primeFactors) :
        0 ≤ (mass S w q (m.factorization q) : ℝ) * pay q (.fin u) :=
      mul_nonneg (Nat.cast_nonneg _) (pay_nn _ _)
    by_cases ht' : u.abv (m : ℚ) = 1
    · obtain ⟨b, hb⟩ := rad_pay x ha u
      refine ⟨.inl b, le_trans ?_ (sub_nonneg.mpr hb)⟩
      have hz : pay m (.fin u) = 0 := by rw [pay_fin, ht', Real.log_one, neg_zero]
      have hi (i : ι) : pay (w (x i)) (.fin u) ≤ pay m (.fin u) := by
        rw [pay_eq u (hn i), pay_eq u hm]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i)) hL
      have hs := Finset.sum_nonpos (s := Finset.univ) fun i _ => (hi i).trans hz.le
      exact sub_nonpos.mpr ((sub_le_self _ (Finset.sum_nonneg hc)).trans (hs.trans hz.ge))
    have hp : p ∣ m := by
      by_contra hn'
      have h1 := (u.abv_eq_one_iff (m : 𝓞 ℚ)).mpr (fun h => hn' ((u.natCast_mem m).mp h))
      rw [show ((m : 𝓞 ℚ) : ℚ) = m from map_natCast (algebraMap (𝓞 ℚ) ℚ) _] at h1
      exact ht' h1
    have hrad : localRad (vals x) (.fin u) ≤ pay m (.fin u) := by
      rw [pay_fin]
      exact (localRad_le _ _).trans (one_step u (by exact_mod_cast hm)
        (lt_of_le_of_ne (fin_nat u m) ht'))
    have hc' : (mass S w p e : ℝ) * L ≤ charge S w m (.fin u) :=
      Finset.single_le_sum hc (Nat.mem_primeFactors.mpr ⟨u.resPrime.prop, hp, hm⟩)
    obtain ⟨b, l, hb, hcount⟩ := forest_gain hx ht
    refine ⟨.inr b, sub_le_sub ?_ hrad⟩
    have hgain : (↑(∑ i, l i) : ℝ) * L ≤ gain x (.fin u) (.inr b) := by
      rw [Nat.cast_sum, Finset.sum_mul, gain, Fintype.sum_option]
      refine le_add_of_nonneg_of_le (lam_nonneg ha _ _) ?_
      exact Finset.sum_le_sum fun i _ => depth_gain ha u b i (l i) (hb i)
    rw [hsum, sub_le_iff_le_add]
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcount) hL
    rw [Nat.cast_add, add_mul] at h
    exact h.trans (add_le_add hgain hc')

lemma integrated {S : Finset ℕ} {w : ℕ → ℕ} {m : ℕ} (hm : m ≠ 0)
    (hw : ∀ y ∈ S, w y ∣ m) {x : ι → ℕ} (hx : ∀ i, x i ∈ S)
    (ha : ∀ i, vals x i ≠ 0) :
    ∃ sel : Place ℚ → Basis ι, (∑ i, Real.log (w (x i))) - budget S w m - Real.log m ≤
      mean (fun v => gain x v (sel v)) - radical (vals x) := by
  choose sel hsel using place_gain hm hw hx ha
  refine ⟨sel, ?_⟩
  have hr : Light (localRad (vals x)) :=
    light_iff_eventually.mpr (Filter.eventually_cofinite.mpr (localRad_fin ha))
  have hl : Light (fun v => gain x v (sel v)) :=
    light_sum_lam (vals x) (fun v => pick (sel v))
  have hs := hasMean_sum (s := Finset.univ) (f := fun i => pay (w (x i)))
    (m := fun i => Real.log (w (x i))) fun i _ => pay_mean _
  rw [radical_eq_mean]
  exact ((hs.sub (charge_mean S w m)).sub (pay_mean m)).le (hl.hasMean.sub hr.hasMean) hsel

end Agreement
