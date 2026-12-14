import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace Moments
open Finset
variable {n d r : ℕ}

abbrev Word (n d : ℕ) := Fin n → Fin d

def moment (a : Word n d) (j : ℕ) := ∑ i, (a i).val * i.val.choose j

def boxes (n d r : ℕ) := ∏ j ∈ range r, ((d - 1) * n.choose (j + 1) + 1)

lemma moment_le (a : Word n d) (j : ℕ) : moment a j ≤ (d - 1) * n.choose (j + 1) := by
  have hockey (l : ℕ) : (∑ i ∈ range l, i.choose j) = l.choose (j + 1) := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, add_comm]
  rw [← hockey, ← Fin.sum_univ_eq_sum_range (fun i => i.choose j), mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (a i).isLt)

/-- Pigeonhole on the first r binomial moments, with the exact denominator. -/
theorem matching (n d r : ℕ) :
    ∃ S : Finset (Word n d), d ^ n ≤ boxes n d r * S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ j < r, moment a j = moment b j := by
  classical
  let B := (j : Fin r) → Fin ((d - 1) * n.choose (j.val + 1) + 1)
  let f (a : Word n d) : B := fun j => ⟨moment a j.val, Nat.lt_succ_of_le (moment_le a j.val)⟩
  let T (v : B) := univ.filter (fun a => f a = v)
  have hB : Fintype.card B = boxes n d r := by
    unfold B boxes
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Fin.prod_univ_eq_prod_range (fun j => (d - 1) * n.choose (j+1) + 1) r
  have hT : ∑ v, (T v).card = d ^ n := by
    have h := sum_fiberwise univ f (fun _ => (1 : ℕ))
    simpa [T, Word, Fintype.card_fun] using h
  have hn : (univ : Finset B).Nonempty :=
    ⟨fun _ => ⟨0, Nat.succ_pos _⟩, mem_univ _⟩
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun v => (T v).card) hn
  refine ⟨T v, ?_, ?_⟩
  · have h := sum_le_sum hv
    rw [hT, sum_const, card_univ, hB, smul_eq_mul] at h
    exact h
  · intro a ha b hb j hj
    have he : f a = f b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    exact congrArg Fin.val (congrFun he ⟨j, hj⟩)

def moduli (n A R : ℕ) (i : Fin n) : ℕ := A + i.val * R
def modulus (n A R : ℕ) : ℕ := ∏ i, moduli n A R i
def cofactor (A R : ℕ) (i : Fin n) := ∏ k ∈ univ.erase i, moduli n A R k

variable {A R : ℕ}

lemma factor (A R : ℕ) (i : Fin n) :
    moduli n A R i * cofactor A R i = modulus n A R :=
  mul_prod_erase _ _ (mem_univ _)

lemma prime_block {p : ℕ} (hp : p.Prime) (h : p ∣ modulus n A R) :
    ∃ i, p ∣ moduli n A R i := by
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff (moduli n A R)).mp h
  exact ⟨i, hi⟩

/-- A prime factor of a block cannot divide the step. -/
lemma large_prime {p t : ℕ} (hp : p.Prime)
    (hA : A = 1 + t * R) {i : Fin n} (hi : p ∣ moduli n A R i) : ¬ p ∣ R := by
  intro h
  have : p ∣ 1 := by
    unfold moduli at hi
    rw [hA] at hi
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h t)).mp
      ((Nat.dvd_add_left (dvd_mul_of_dvd_right h _)).mp hi)
  exact hp.not_dvd_one this

theorem block_coprime {t : ℕ} (hA : A = 1 + t * R)
    (hR : ∀ k, 0 < k → k ≤ n → k ∣ R) (i : Fin n) :
    (moduli n A R i).Coprime (cofactor A R i) := by
  apply Nat.coprime_of_dvd
  intro p hp hi hc
  obtain ⟨j, hj, hj'⟩ := (hp.prime.dvd_finsetProd_iff (moduli n A R)).mp hc
  have hn := large_prime hp hA hi
  have aux (k l : Fin n) (hkl : k < l) (hk : p ∣ moduli n A R k)
      (hl : p ∣ moduli n A R l) : False := by
    have h : p ∣ (l.val - k.val) * R := by
      rw [Nat.sub_mul, ← Nat.add_sub_add_left A]
      exact Nat.dvd_sub hl hk
    exact hn (((hp.dvd_mul.mp h).resolve_right hn).trans
      (hR _ (Nat.sub_pos_of_lt hkl) ((Nat.sub_le _ _).trans l.isLt.le)))
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
  · exact aux j i h hj' hi
  · exact aux i j h hi hj'

def value (A R : ℕ) (a : Word n d) (j : ℕ) :=
  ∑ i, (a i).val * i.val.choose j * cofactor A R i

lemma value_mod (A R : ℕ) (a : Word n d) (i : Fin n) :
    value A R a 0 ≡ (a i).val * cofactor A R i [MOD moduli n A R i] := by
  unfold value
  rw [← sum_erase_add _ _ (mem_univ i), Nat.choose_zero_right, mul_one]
  have h : moduli n A R i ∣ ∑ k ∈ univ.erase i,
      (a k).val * k.val.choose 0 * cofactor A R k := by
    apply dvd_sum
    intro k hk
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _
      (mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ _⟩)) _
  exact (Nat.modEq_zero_iff_dvd.mpr h).add_right _ |>.trans (by rw [zero_add])

variable (hc : ∀ i, (moduli n A R i).Coprime (cofactor A R i))
include hc in
lemma injective (hd : d ≤ A) :
    Function.Injective (fun a : Word n d => value A R a 0) := by
  intro a b h
  funext i
  have h' := value_mod A R a i
  change value A R a 0 = value A R b 0 at h
  rw [h] at h'
  have hmod := Nat.ModEq.cancel_right_of_coprime (hc i)
    (h'.symm.trans (value_mod _ _ b i))
  have hle : d ≤ moduli n A R i := hd.trans (Nat.le_add_right _ _)
  exact Fin.ext (hmod.eq_of_lt_of_lt ((a i).isLt.trans_le hle) ((b i).isLt.trans_le hle))

include hc in
lemma few (S : Finset (Word n d)) (z : ℕ) (hz : ∀ a ∈ S, z ≤ value A R a 0)
    {p : ℕ} (hp : p.Prime) (hpm : p ∣ modulus n A R) :
    (((S.image fun a => value A R a 0 - z).image
      fun y => y % (p ^ (modulus n A R).factorization p))).card ≤ d := by
  let q := p ^ (modulus n A R).factorization p
  obtain ⟨i, hi⟩ := prime_block hp hpm
  have hq : q ∣ moduli n A R i := by
    apply ((Nat.Coprime.of_dvd_left hi (hc i)).pow_left _).dvd_of_dvd_mul_right
    rw [factor]
    exact Nat.ordProj_dvd _ _
  let F (a : Word n d) := (value A R a 0 - z) % q
  let g (a : Word n d) := (a i).val
  have h (a : Word n d) (ha : a ∈ S) (b : Word n d) (hb : b ∈ S)
      (hab : g a = g b) : F a = F b := by
    have h' := value_mod A R a i
    change (a i).val = (b i).val at hab
    rw [hab] at h'
    exact (Nat.ModEq.of_dvd hq (h'.trans (value_mod _ _ b i).symm)).sub_right
      (hz _ ha) (hz _ hb)
  rw [image_image]
  change (S.image F).card ≤ d
  have hrep : ∀ y : ↥(S.image F), ∃ a ∈ S, F a = y.val :=
    fun y => mem_image.mp y.property
  choose rep hS hr using hrep
  let G (y : ↥(S.image F)) := rep y i
  have hg : Function.Injective G := by
    intro y t he
    apply Subtype.ext
    exact (hr y).symm.trans ((h _ (hS y) _ (hS t) (congrArg Fin.val he)).trans (hr t))
  simpa using Fintype.card_le_of_injective G hg

/-- Staying in the binomial basis gives cancellation without a power series. -/
lemma recurrence (A R : ℕ) (a : Word n d) (j : ℕ) :
    (A + j * R) * value A R a j + ((j + 1) * R) * value A R a (j + 1) =
    modulus n A R * moment a j := by
  unfold value moment
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  have h : i.val * i.val.choose j =
      j * i.val.choose j + (j + 1) * i.val.choose (j + 1) := by
    have h' := Nat.add_one_mul_choose_eq i.val j
    rw [Nat.choose_succ_succ] at h'
    nlinarith only [h']
  rw [← factor A R i]
  unfold moduli
  have eq := congrArg (fun z => R * (a i).val * cofactor A R i * z) h
  nlinarith only [eq]

def gap (A R : ℕ) (a b : Word n d) (j : ℕ) : ℝ :=
  |(value A R a j : ℝ) - value A R b j|

lemma cancel (A R : ℕ) (a b : Word n d) (j : ℕ) (h : moment a j = moment b j) :
    (A : ℝ) * gap A R a b j ≤ ((j : ℝ) + 1) * R * gap A R a b (j + 1) := by
  have he : (A + j * R : ℕ) * value A R a j + ((j + 1) * R) * value A R a (j + 1) =
      (A + j * R) * value A R b j + ((j + 1) * R) * value A R b (j + 1) := by
    rw [recurrence, recurrence, h]
  have he' : (↑(A + j * R : ℕ) : ℝ) * ((value A R a j : ℝ) - value A R b j) =
      (↑((j + 1) * R : ℕ) : ℝ) * ((value A R b (j+1) : ℝ) - value A R a (j+1)) := by
    rw [mul_sub, mul_sub, sub_eq_sub_iff_add_eq_add, add_comm _ ((↑(A + j * R : ℕ) : ℝ) * _)]
    exact_mod_cast he
  have h' := congrArg abs he'
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (A + j * R)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((j + 1) * R)), abs_sub_comm (value A R b (j+1) : ℝ)] at h'
  push_cast at h'
  unfold gap
  rw [← h']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)

def scale (n d r R : ℕ) := r.factorial * R ^ r * ((d - 1) * n.choose (r + 1))

lemma diameter (A R : ℕ) (a b : Word n d) (h : ∀ j < r, moment a j = moment b j) :
    (A : ℝ) ^ (r+1) * gap A R a b 0 ≤ scale n d r R * (modulus n A R : ℝ) := by
  have hi (j : ℕ) (hj : j ≤ r) :
      (A : ℝ) ^ j * gap A R a b 0 ≤ j.factorial * (R : ℝ) ^ j * gap A R a b j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg (α := ℝ) A)
      have h2 := mul_le_mul_of_nonneg_left (cancel A R a b j (h j hj))
        (show 0 ≤ (j.factorial : ℝ) * R ^ j by positivity)
      rw [Nat.factorial_succ, pow_succ, pow_succ]
      push_cast
      linarith only [h1, h2]
  have hv (c : Word n d) : (A : ℝ) * value A R c r ≤
      (↑((d-1) * n.choose (r+1)) : ℝ) * modulus n A R := by
    have h1 := Nat.mul_le_mul_right (value A R c r) (Nat.le_add_right A (r * R))
    have h2 := (Nat.le_add_right _ _).trans (recurrence A R c r).le
    have h3 := Nat.mul_le_mul_left (modulus n A R) (moment_le c r)
    rw [mul_comm _ (modulus n A R : ℝ)]
    exact_mod_cast h1.trans (h2.trans h3)
  have hg : (A : ℝ) * gap A R a b r ≤
      (↑((d-1) * n.choose (r+1)) : ℝ) * modulus n A R := by
    unfold gap
    rw [← abs_of_nonneg (Nat.cast_nonneg A : (0 : ℝ) ≤ A), ← abs_mul, mul_sub]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (hv a),
      (sub_le_self _ (by positivity)).trans (hv b)⟩
  have h1 := mul_le_mul_of_nonneg_left (hi r le_rfl) (Nat.cast_nonneg (α := ℝ) A)
  have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ (r.factorial : ℝ) * R ^ r by positivity)
  rw [pow_succ, scale, Nat.cast_mul, Nat.cast_mul (α := ℝ) r.factorial, Nat.cast_pow]
  linarith only [h1, h2]

end Moments
