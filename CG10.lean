/-
SPDX-License-Identifier: Apache-2.0
Changed 2026-12-15 for Cilleruelo–Granville Conjecture 10.
Adapted portions of OpenAI, OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound
and Max Guillabert, crx-erdos-886 (Derivations). See NOTICE.
-/
import Mathlib.Combinatorics.Nullstellensatz
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties
import OAI.NumberTheory.ABC.Curve.HomogeneousEvaluation
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
The reduction for Cilleruelo and Granville, Conjecture 10 (2006).
The explicit input is UniformFormsBound from openai/math.
Frame and chart calculations adapted from OAI's JointRadicalBound.lean.
The finite-place norm conventions follow max-otc/crx-erdos-886, Derivations.lean.
-/
noncomputable section
namespace CG10
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Gauge hiding height
open MvPolynomial
open Fintype (card)
open scoped NumberField
variable {ι : Type} [DecidableEq ι] {K : Type} [Field K]

abbrev Forest (ι : Type) := {r : ι → ι // ∀ i, r (r i) = r i}

def idF : Forest ι := ⟨id, fun _ => rfl⟩
def star (j : ι) : Forest ι := ⟨fun _ => j, fun _ => rfl⟩

instance [Nontrivial ι] : Nontrivial (Forest ι) := by
  obtain ⟨i,j,h⟩ := exists_pair_ne ι
  exact ⟨idF, star j, fun he => h (congrFun (congrArg Subtype.val he) i)⟩

def a (z : ι → K) : Option (ι × ι) → K
  | none => 1
  | some (i,j) => if j = i then z i else z j - z i

def idx (b : Forest ι) : Option ι → Option (ι × ι)
  | none => none
  | some i => some (i, b.val i)

section
variable {R : Type} [Ring R]
def mat (R : Type) [Ring R] (b : Forest ι) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun i j =>
    if i.map b.val = i then (if i = j then 1 else 0)
    else (if i.map b.val = j then 1 else 0) - (if i = j then 1 else 0)

lemma mat_map (b : Forest ι) :
    (mat ℤ b).map (Int.castRingHom R) = mat R b := by
  ext
  simp only [Matrix.map_apply, mat, Matrix.of_apply]
  split_ifs <;> simp

variable [Fintype ι]
lemma mat_mulVec (b : Forest ι) (x : Option ι → R) (i : Option ι) :
    (mat R b).mulVec x i = if i.map b.val = i then x i else x (i.map b.val) - x i := by
  by_cases h : i.map b.val = i <;>
    simp [mat, Matrix.mulVec, dotProduct, h, sub_mul, ite_mul, Finset.sum_sub_distrib]

lemma mat_mul (b : Forest ι) : mat ℤ b * mat ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  ext i
  have hh : (i.map b.val).map b.val = i.map b.val := by
    cases i <;> simp [b.property]
  simp only [mat_mulVec, hh, ↓reduceIte]
  split_ifs <;> simp_all

def frame (b : Forest ι) : (Matrix (Option ι) (Option ι) ℤ)ˣ :=
  ⟨_, _, mat_mul b, mat_mul b⟩

lemma relation (z : ι → K) (b : Forest ι) :
    ((frame b).val.map (Int.castRingHom K)).mulVec (a z ∘ idx b) = a z ∘ idx idF := by
  rw [show (frame b).val = mat ℤ b from rfl, mat_map]
  funext i
  rw [mat_mulVec]
  cases i with
  | none => rfl
  | some i =>
    by_cases h : b.val i = i <;> simp [idx, h, idF, a, b.property]
end

def chart (P : MvPolynomial (Option ι) ℚ) : MvPolynomial ι ℚ :=
  bind₁ (fun i => i.elim 1 X) P

lemma aeval_chart [Algebra ℚ K] (P : MvPolynomial (Option ι) ℚ) (z : ι → K) :
    aeval z (chart P) = aeval (a z ∘ idx idF) P := by
  rw [chart, aeval_bind₁]
  have : (fun i : Option ι => aeval z (i.elim 1 X : MvPolynomial ι ℚ)) = a z ∘ idx idF := by
    funext i
    cases i <;> simp [idx, idF, a]
  rw [this]

lemma chart_ne {P : MvPolynomial (Option ι) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hd : P.IsHomogeneous d) : chart P ≠ 0 := by
  intro h
  apply mul_ne_zero hp (X_ne_zero none)
  apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
  intro x
  rw [map_mul, eval_X, ← aeval_eq_eval]
  rcases eq_or_ne (x none) 0 with h₀|h₀
  · rw [h₀, mul_zero]
  let z (i : ι) := x (some i) / x none
  have hx : x none • (a z ∘ idx idF) = x := by
    funext i
    cases i <;> simp [idx, idF, a, z, mul_div_cancel₀ _ h₀]
  nth_rw 1 [← hx]
  rw [OAI.NumberTheory.ABC.Curve.aeval_smul hd, ← aeval_chart, h, map_zero, mul_zero, zero_mul]

variable [Fintype ι]

def sep (ι : Type) [Fintype ι] [DecidableEq ι] : MvPolynomial ι ℚ :=
  ∏ i : ι, ∏ j : ι, if j = i then X i else X j - X i

lemma sep_ne : sep ι ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  split
  · exact X_ne_zero _
  · exact sub_ne_zero.mpr (X_injective.ne ‹j ≠ i›)

def vals (x : ι → ℕ) : Option (ι × ι) → ℚ := a (fun i => (x i : ℚ))

lemma grid {P : MvPolynomial (Option ι) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hd : P.IsHomogeneous d)
    (S : Finset ℕ) (hS : (chart P * sep ι).totalDegree < S.card) :
    ∃ x : ι → ℕ, (∀ i, x i ∈ S) ∧ (∀ i, vals x i ≠ 0) ∧
       aeval (vals x ∘ idx idF) P ≠ 0 := by
  let Q := chart P * sep ι
  have hQ : Q ≠ 0 := mul_ne_zero (chart_ne hp hd) sep_ne
  have he : ∃ z : ι → ℚ, (∀ i, z i ∈ S.image (fun n : ℕ => (n : ℚ))) ∧ eval z Q ≠ 0 := by
    by_contra! hn
    apply hQ
    refine eq_zero_of_eval_zero_at_prod_finset Q (fun _ => S.image (fun n : ℕ => (n : ℚ))) (fun i => ?_) hn
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    exact lt_of_le_of_lt (degreeOf_le_totalDegree Q i) hS
  obtain ⟨z,hz,hq⟩ := he
  choose x hx heq using fun i => Finset.mem_image.mp (hz i)
  have ez : z = fun i => (x i : ℚ) := funext fun i => (heq i).symm
  subst z
  unfold Q at hq
  rw [← aeval_eq_eval, map_mul] at hq
  refine ⟨x, hx, ?_, ?_⟩
  · have hs := right_ne_zero_of_mul hq
    rw [sep, map_prod] at hs
    rintro (_|⟨i,j⟩)
    · exact one_ne_zero
    have ht := Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _)
    rw [map_prod] at ht
    have hu := Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ _)
    by_cases h : j = i <;> simpa [vals, a, h] using hu
  · rw [vals, ← aeval_chart]
    exact left_ne_zero_of_mul hq

lemma reps [Nonempty ι] (f : ι → ℕ) :
    ∃ b : Forest ι, (∀ i, f (b.val i) = f i) ∧
        (Finset.univ.filter (fun i => b.val i = i)).card ≤ (Finset.univ.image f).card := by
  classical
  let g : ℕ → ι := Function.invFun f
  have key : ∀ i, f (g (f i)) = f i := fun i => Function.invFun_eq ⟨i,rfl⟩
  let b : Forest ι := ⟨fun i => g (f i), fun i => congrArg g (key i)⟩
  refine ⟨b, key, Finset.card_le_card_of_injOn f ?_ ?_⟩
  · exact fun i _ => Finset.mem_image_of_mem f (Finset.mem_univ i)
  · intro i hi j hj he
    exact (Finset.mem_filter.mp hi).2.symm.trans ((congrArg g he).trans (Finset.mem_filter.mp hj).2)

lemma fin_nat (u : FinPlace ℚ) (m : ℕ) : u.abv (m : ℚ) ≤ 1 := by
  have hn : ((m : 𝓞 ℚ) : ℚ) = m := map_natCast (algebraMap (𝓞 ℚ) ℚ) m
  simpa only [hn] using u.abv_le_one (m : 𝓞 ℚ)

lemma fin_int (u : FinPlace ℚ) (m : ℤ) : u.abv (m : ℚ) ≤ 1 := by
  have hn : ((m : 𝓞 ℚ) : ℚ) = m := map_intCast (algebraMap (𝓞 ℚ) ℚ) m
  simpa only [hn] using u.abv_le_one (m : 𝓞 ℚ)

lemma inf_nat (w : NumberField.InfinitePlace ℚ) (m : ℕ) :
    (Place.inf w).abv (m : ℚ) = m := by
  change w (m : ℚ) = (m : ℝ)
  rw [Rat.infinitePlace_apply]
  simp

omit [Fintype ι] in
lemma fin_val (u : FinPlace ℚ) (x : ι → ℕ) (i : Option (ι × ι)) :
    u.abv (vals x i) ≤ 1 := by
  rcases i with _ | ⟨i,j⟩
  · exact (map_one u.abv).le
  simp only [vals, a]
  split
  · exact fin_nat _ _
  · simpa using fin_int u ((x j : ℤ) - x i)

lemma max_fin (u : FinPlace ℚ) (x : ι → ℕ) : (Place.fin u).abvMax (vals x) = 1 := by
  apply le_antisymm
  · exact Place.abvMax_le _ zero_le_one (fin_val u x)
  · have h := (Place.fin u).le_abvMax (Set.finite_range (vals x)) none
    simpa only [vals, a, map_one] using h

lemma ht_le (x : ι → ℕ) {H : ℝ} (hH : 1 ≤ H) (hx : ∀ i, (x i : ℝ) ≤ H) :
    projectiveHeight (vals x) ≤ Real.log H := by
  apply HasMean.le (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range _))
    (hasMean_arch (P := Place ℚ) (Real.log H))
  intro v
  cases v with
  | fin u => rw [max_fin, Real.log_one, arch_eq_zero (Place.not_isInf_fin u)]
  | inf w =>
    rw [arch_eq (Place.isInf_inf w)]
    have hh := (Place.inf w).le_abvMax (Set.finite_range (vals x)) none
    have hpos : 0 < (Place.inf w).abvMax (vals x) := lt_of_lt_of_le (by simp [vals, a]) hh
    apply Real.log_le_log hpos
    apply Place.abvMax_le _ (zero_le_one.trans hH)
    rintro (_ | ⟨i,j⟩)
    · simpa [vals, a] using hH
    simp only [vals, a]
    split
    · rw [inf_nat]; exact hx i
    · rcases le_total (x i) (x j) with hij|hji
      · rw [← Nat.cast_sub hij, inf_nat]
        exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hx _)
      · rw [AbsoluteValue.map_sub, ← Nat.cast_sub hji, inf_nat]
        exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (hx _)

lemma val_drop (u : FinPlace ℚ) {m : ℕ} (hm : m ≠ 0) {s t : ℕ}
    (h : s ≡ t [MOD u.resPrime.val ^ m.factorization u.resPrime.val]) :
    u.abv ((t : ℚ) - s) ≤ u.abv (m : ℚ) := by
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
  obtain ⟨z,hz⟩ := h.dvd
  have hit : (t : ℚ) - s = (q : ℚ) * z := by
    have h1 : (t : ℤ) - s = (q : ℤ) * z := hz
    exact_mod_cast h1
  rw [he, hit, map_mul]
  exact mul_le_of_le_one_right (u.abv.nonneg _) (fin_int u z)

lemma one_step (u : FinPlace ℚ) {z : ℚ} (hz : z ≠ 0) (hlt : u.abv z < 1) :
    OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step (Place.fin u) ≤
       - Real.log (u.abv z) := by
  have he := u.abv_eq_step hz
  rw [he] at hlt ⊢
  have hne := (zpow_lt_one_iff_right₀ u.one_lt_step).mp hlt
  have hl : (Real.log (u.resPrime.val : ℝ) / u.e) = Real.log u.step := by
    unfold FinPlace.step
    rw [Real.log_rpow (by exact_mod_cast u.resPrime.prop.pos), div_eq_inv_mul]
  change Real.log (u.resPrime.val : ℝ) / u.e ≤ _
  rw [hl, Real.log_zpow, ← neg_mul]
  refine le_mul_of_one_le_left (Real.log_nonneg u.one_lt_step.le) ?_
  have h := Int.add_one_le_of_lt (neg_pos.mpr hne)
  rw [zero_add] at h
  exact_mod_cast h

omit [Fintype ι] [DecidableEq ι] in
lemma every_form (i : Option (ι × ι)) : ∃ (b : Forest ι) (j : Option ι), idx b j = i := by
  rcases i with _ | ⟨i,j⟩
  · exact ⟨idF, none, rfl⟩
  · exact ⟨star j, some i, rfl⟩

def loss (x : ι → ℕ) (v : Place ℚ) (b : Forest ι) :=
    ∑ j, lam (vals x) v (idx b j)

lemma loss_nn (x : ι → ℕ) (ha : ∀ i, vals x i ≠ 0) (v : Place ℚ) (b : Forest ι) :
    0 ≤ loss x v b := Finset.sum_nonneg fun _ _ => lam_nonneg ha _ _

lemma rad_pay (x : ι → ℕ) (ha : ∀ i, vals x i ≠ 0) (u : FinPlace ℚ) :
    ∃ b, localRad (vals x) (.fin u) ≤ loss x (.fin u) b := by
  by_cases h : ∀ i, u.abv (vals x i) = 1
  · refine ⟨idF, ?_⟩
    rw [localRad_eq_zero (fun i j => (h i).trans (h j).symm)]
    exact loss_nn _ ha _ _
  push Not at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,j,hj⟩ := every_form i
  refine ⟨b, ?_⟩
  apply le_trans _ (Finset.single_le_sum (f := fun t => lam (vals x) (.fin u) (idx b t))
    (fun _ _ => lam_nonneg ha _ _) (Finset.mem_univ j))
  rw [hj, lam, max_fin, Real.log_one, zero_sub]
  exact (localRad_le _ _).trans (one_step u (ha i) (lt_of_le_of_ne (fin_val u x i) hi))

variable [Nonempty ι]

def Few (S : Finset ℕ) (m d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m →
    (S.image (fun n => n % (p ^ m.factorization p))).card ≤ d

lemma local_gain {S : Finset ℕ} {m d : ℕ} (hm : m ≠ 0) (hf : Few S m d)
    {x : ι → ℕ} (hx : ∀ i, x i ∈ S) (ha : ∀ i, vals x i ≠ 0) (v : Place ℚ) :
    ∃ b, ((card ι : ℝ) - d - 1) * (arch v (Real.log m) - Real.log (abv v (m : ℚ))) ≤
      loss x v b - localRad (vals x) v := by
  cases v with
  | inf w =>
    refine ⟨idF, ?_⟩
    rw [arch_eq (Place.isInf_inf w), abv_place, inf_nat, sub_self, mul_zero, localRad_inf, sub_zero]
    exact loss_nn x ha _ _
  | fin u =>
    rw [arch_eq_zero (Place.not_isInf_fin u), abv_place, Place.abv_fin, zero_sub]
    by_cases ht : u.abv (m : ℚ) = 1
    · obtain ⟨b,hb⟩ := rad_pay x ha u
      exact ⟨b, by rw [ht, Real.log_one, neg_zero, mul_zero]; exact sub_nonneg.mpr hb⟩
    have hp : u.resPrime.val ∣ m := by
      by_contra hn
      have hn' := (u.abv_eq_one_iff (m : 𝓞 ℚ)).mpr (fun h => hn ((u.natCast_mem m).mp h))
      rw [show ((m : 𝓞 ℚ) : ℚ) = m from map_natCast (algebraMap (𝓞 ℚ) ℚ) _] at hn'
      exact ht hn'
    let L := -Real.log (u.abv (m : ℚ))
    have hL : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos (u.abv.nonneg _) (fin_nat u m))
    have hrad : localRad (vals x) (.fin u) ≤ L :=
      (localRad_le _ _).trans (one_step u (by exact_mod_cast hm) (lt_of_le_of_ne (fin_nat u m) ht))
    let q := u.resPrime.val ^ m.factorization u.resPrime.val
    obtain ⟨b,hb,hcard⟩ := reps (fun i => x i % q)
    refine ⟨b, ?_⟩
    have hcount : (Finset.univ.filter (fun i => b.val i = i)).card ≤ d := by
      refine hcard.trans ((Finset.card_le_card ?_).trans (hf _ u.resPrime.prop hp))
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨x i,hx i,rfl⟩
    let F (i : ι) := lam (vals x) (.fin u) (idx b (some i))
    have hpt (i : ι) : L ≤ F i + (if b.val i = i then (1 : ℝ) else 0) * L := by
      have hnn : 0 ≤ F i := lam_nonneg ha _ _
      by_cases he : b.val i = i
      · rw [ite_eq_left he, one_mul]; exact le_add_of_nonneg_left hnn
      rw [ite_eq_right he, zero_mul, add_zero]
      have hle : u.abv (vals x (idx b (some i))) ≤ u.abv (m : ℚ) := by
        simp only [idx, vals, a, ite_eq_right he]
        exact val_drop u hm (s := x i) (t := x (b.val i)) (hb i).symm
      dsimp [F, lam]
      rw [max_fin, Real.log_one, zero_sub]
      exact neg_le_neg (Real.log_le_log (u.abv.pos (ha _)) hle)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum
    have hc := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcount) hL
    have hloss : ∑ i, F i ≤ loss x (.fin u) b := by
      rw [loss, Fintype.sum_option]
      exact le_add_of_nonneg_left (lam_nonneg ha _ _)
    change ((card ι : ℝ) - d - 1) * L ≤ _
    linarith

lemma total_gain {S : Finset ℕ} {m d : ℕ} (hm : m ≠ 0) (hf : Few S m d)
    {x : ι → ℕ} (hx : ∀ i, x i ∈ S) (ha : ∀ i, vals x i ≠ 0) :
    ∃ sel : Place ℚ → Forest ι, ((card ι : ℝ) - d - 1) * Real.log m ≤
       mean (fun v => loss x v (sel v)) - radical (vals x) := by
  choose sel hsel using local_gain hm hf hx ha
  refine ⟨sel, ?_⟩
  have hr : Light (localRad (vals x)) :=
    light_iff_eventually.mpr (Filter.eventually_cofinite.mpr (localRad_fin ha))
  have hl : Light (fun v => loss x v (sel v)) :=
    light_sum_lam (vals x) (fun v => idx (sel v))
  have hm' := ((hasMean_arch (P := Place ℚ) (Real.log m)).sub
    (hasMean_log (P := Place ℚ) (m : ℚ))).const_mul ((card ι : ℝ) - d - 1)
  rw [radical_eq_mean]
  simpa only [sub_zero] using hm'.le (hl.hasMean.sub hr.hasMean) hsel

omit [Nonempty ι] in
theorem bound_for [Nontrivial ι] {deg : ℕ → ℕ → ℕ → ℕ} (hLF : UniformFormsBound deg)
    (d : ℕ) (ε : ℝ) (he : 0 < ε) (hk : (d : ℝ) + 4 ≤ card ι * ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ S : Finset ℕ,
      (∀ x ∈ S, (x : ℝ) < (m : ℝ) ^ (1 - ε)) → Few S m d → S.card ≤ N := by
  classical
  let n := card (Option ι)
  let t := card (Option (ι × ι))
  let E := 100 * n ^ 2 * t
  have hn : 0 < n := Fintype.card_pos
  have ht : 0 < t := Fintype.card_pos
  have hE : 10 * n ≤ E := by
    have hn1 : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
    have h1 : 100 * n ^ 2 ≤ E := by
      simpa [E] using Nat.mul_le_mul_left (100 * n ^ 2) ht
    omega
  have hf : factor (Option ι) (Option (ι × ι)) E = (card ι : ℝ) + 2 := by
    have hg : 100 * (n : ℝ)^2 * (t : ℝ) ≠ 0 := by positivity
    change (n : ℝ) + 100 * (n : ℝ) ^ 2 * t / (E : ℝ) = _
    unfold E
    push_cast
    rw [div_self hg]
    simp [n, Fintype.card_option]
    ring
  obtain ⟨P,hP,hd,h⟩ := (hLF (Option ι) (Forest ι)).2 (Option (ι × ι)) idx idF frame E hE
  obtain ⟨C,hC⟩ := h 1 one_pos
  let R := C * cost 1 ℚ
  refine ⟨max (chart P * sep ι).totalDegree ⌈Real.exp R⌉₊, ?_⟩
  intro m hm S hS hmod
  by_cases hsmall : S.card ≤ (chart P * sep ι).totalDegree
  · exact hsmall.trans (le_max_left _ _)
  obtain ⟨x,hx,ha,hp⟩ := grid hP hd S (lt_of_not_ge hsmall)
  obtain ⟨sel,hsel⟩ := total_gain hm hmod hx ha
  have hlf := hC ℚ (vals x) hp ha (fun b => relation (fun i => (x i : ℚ)) b) sel
  rw [hf] at hlf
  have hmp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hHt : 1 ≤ (m : ℝ) ^ (1 - ε) := by
    let i : ι := Classical.arbitrary ι
    have hxi : x i ≠ 0 := by
      intro hz
      exact ha (some (i,i)) (by simp [vals,a,hz])
    have hlo : (1 : ℝ) ≤ x i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hxi
    exact hlo.trans (hS _ (hx i)).le
  have hh := ht_le x hHt (fun i => (hS _ (hx i)).le)
  rw [Real.log_rpow hmp] at hh
  have hl := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ card ι + 2 by positivity)
  have hlog : Real.log (m : ℝ) ≤ R := by
    change ((card ι : ℝ) - d - 1) * _ ≤
      mean (fun v => ∑ i, lam (vals x) v (idx (sel v) i)) - _ at hsel
    have hx1 := mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg m)
    have hx2 := mul_nonneg he.le (Real.log_natCast_nonneg m)
    unfold R
    linarith only [hl, hlf, hsel, hx1, hx2]
  have hmb : m ≤ ⌈Real.exp R⌉₊ := by
    have hmr := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hmp] at hmr
    exact_mod_cast hmr.trans (Nat.le_ceil (Real.exp R))
  have hsub : S ⊆ Finset.range m := by
    intro y hy
    apply Finset.mem_range.mpr
    have hem := Real.rpow_le_rpow_of_exponent_le h1 (show 1 - ε ≤ 1 by linarith)
    rw [Real.rpow_one] at hem
    exact_mod_cast lt_of_lt_of_le (hS _ hy) hem
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact hcard.trans (hmb.trans (le_max_right _ _))

/-- Cilleruelo–Granville Conjecture 10 in the equivalent finite-set form.
The hypotheses restrict only residues at the full prime powers dividing m. -/
theorem conjecture10 {deg : ℕ → ℕ → ℕ → ℕ} (hLF : UniformFormsBound deg)
    (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ S : Finset ℕ,
      (∀ x ∈ S, (x : ℝ) < (m : ℝ) ^ (1 - ε)) →
      (∀ p : ℕ, p.Prime → p ∣ m →
          (S.image (fun x => x % (p ^ m.factorization p))).card ≤ d) → S.card ≤ N := by
  let k := ⌈((d : ℝ) + 4) / ε⌉₊
  apply bound_for (ι := Fin (k + 2)) hLF d ε he
  rw [Fintype.card_fin]
  have hc : (d : ℝ) + 4 ≤ (k : ℝ) * ε := (div_le_iff₀ he).mp (Nat.le_ceil _)
  push_cast
  linarith


/-- Integers in the half-open interval specified in Conjecture 10. -/
noncomputable def solutions (m : ℕ) (ε : ℝ) (Ω : ℕ → Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range ⌈(m : ℝ) ^ (1 - ε)⌉₊).filter fun x =>
    ∀ p : ℕ, p.Prime → p ∣ m →
      x % (p ^ m.factorization p) ∈ Ω (p ^ m.factorization p)

/-- The literal list version. The lists can even depend on the modulus. -/
theorem lists {deg : ℕ → ℕ → ℕ → ℕ} (hLF : UniformFormsBound deg)
    (d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ Ω : ℕ → Finset ℕ,
      (∀ p : ℕ, p.Prime → p ∣ m → (Ω (p ^ m.factorization p)).card ≤ d) →
      (solutions m ε Ω).card ≤ N := by
  classical
  obtain ⟨N,hN⟩ := conjecture10 hLF d ε he
  refine ⟨N, ?_⟩
  intro m hm Ω hΩ
  apply hN m hm
  · intro x hx
    exact Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
  · intro p hp hpm
    refine (Finset.card_le_card ?_).trans (hΩ p hp hpm)
    intro r hr
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp hx).2 p hp hpm

#print axioms conjecture10
#print axioms lists
end CG10
