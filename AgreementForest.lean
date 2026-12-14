import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

noncomputable section
namespace Agreement
open Finset
variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Total number of occupied residues, counting each active level once. -/
def mass (S : Finset ℕ) (w : ℕ → ℕ) (p e : ℕ) : ℕ :=
  ∑ j ∈ range e, ((S.filter fun x => j < (w x).factorization p).image
    fun x => x % p ^ (j + 1)).card

abbrev Lower (ι : Type) [LinearOrder ι] := {r : ι → ι // ∀ i, r i ≤ i}

omit [LinearOrder ι] in
private lemma layers (t : ι → ℕ) {e : ℕ} (ht : ∀ i, t i ≤ e) :
    (∑ i, t i) = ∑ j ∈ range e, (univ.filter fun i => j < t i).card := by
  have h (i : ι) : (range e).filter (fun j => j < t i) = range (t i) := by
    ext j
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp fun hj => hj.trans_le (ht i)
  have h' (j : ℕ) : (univ.filter fun i => j < t i).card =
      ∑ i, if j < t i then 1 else 0 := by simp [sum_boole]
  simp_rw [h']
  rw [sum_comm]
  simp [sum_boole, h]

/-- Connect each point to an earlier one at the greatest attainable depth.
At each level only the least index in each occupied residue can lose credit. -/
theorem forest_gain {S : Finset ℕ} {w : ℕ → ℕ} {x : ι → ℕ}
    (hx : ∀ i, x i ∈ S) {p e : ℕ} (ht : ∀ i, (w (x i)).factorization p ≤ e) :
    ∃ (b : Lower ι) (l : ι → ℕ),
      (∀ i, l i ≠ 0 → b.val i < i ∧ x i ≡ x (b.val i) [MOD p ^ l i]) ∧
      ∑ i, (w (x i)).factorization p ≤ (∑ i, l i) + mass S w p e := by
  classical
  let t i := (w (x i)).factorization p
  let good (i : ι) (a : ℕ) := ∃ k < i, a ≤ t k ∧ x i ≡ x k [MOD p ^ a]
  let U (i : ι) := (range (t i + 1)).filter fun a => a = 0 ∨ good i a
  have huv (i : ι) : (U i).Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (Nat.succ_pos _), Or.inl rfl⟩⟩
  let l i := (U i).max' (huv i)
  have hl (i : ι) : l i ≤ t i ∧ (l i = 0 ∨ good i (l i)) := by
    simpa only [U, mem_filter, mem_range, Nat.lt_succ_iff] using
      (show l i ∈ U i from max'_mem _ _)
  have hb (i : ι) : ∃ k ≤ i, l i ≠ 0 → k < i ∧ x i ≡ x k [MOD p ^ l i] := by
    rcases (hl i).2 with hz | ⟨k, hk, _, hmod⟩
    · exact ⟨i, le_rfl, fun hn => (hn hz).elim⟩
    exact ⟨k, hk.le, fun _ => ⟨hk, hmod⟩⟩
  choose b hble hb using hb
  refine ⟨⟨b, hble⟩, l, hb, ?_⟩
  rw [layers t ht, layers l (fun i => (hl i).1.trans (ht i)), mass, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  let V := univ.filter fun i => j < t i ∧ l i ≤ j
  have hsplit : univ.filter (fun i => j < t i) ⊆ (univ.filter fun i => j < l i) ∪ V := by
    intro i hi
    have ht' := (mem_filter.mp hi).2
    rcases lt_or_ge j (l i) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ht', h⟩)
  refine (card_le_card hsplit).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  have contra (i k : ι) (hi : i ∈ V) (hk : k ∈ V) (hki : k < i)
      (hmod : x i ≡ x k [MOD p ^ (j + 1)]) : False := by
    obtain ⟨hti, hli⟩ := (mem_filter.mp hi).2
    have hmem : j + 1 ∈ U i := mem_filter.mpr
      ⟨mem_range.mpr (by omega), Or.inr ⟨k, hki, (mem_filter.mp hk).2.1, hmod⟩⟩
    exact (Nat.not_succ_le_self j) ((le_max' _ _ hmem).trans hli)
  apply card_le_card_of_injOn fun i => x i % p ^ (j + 1)
  · intro i hi
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx i, (mem_filter.mp hi).2.1⟩)
  · intro i hi k hk hmod
    rcases lt_trichotomy k i with h|h|h
    · exact (contra i k hi hk h hmod).elim
    · exact h.symm
    · exact (contra k i hk hi h hmod.symm).elim

/-- The row at a root keeps its coordinate. Other rows take differences. -/
def lowerMat (b : Lower ι) : Matrix (Option ι) (Option ι) ℤ :=
  Matrix.of fun i j =>
    if i.map b.val = i then (if i = j then 1 else 0)
    else (if i.map b.val = j then 1 else 0) - (if i = j then 1 else 0)

theorem lower_unit (b : Lower ι) : IsUnit (lowerMat b) := by
  let : Fintype (WithBot ι) := inferInstanceAs (Fintype (Option ι))
  let M : Matrix (WithBot ι) (WithBot ι) ℤ := lowerMat b
  have ht : M.IsLowerTriangular := by
    intro i j h
    change i < j at h
    have hb : @LE.le (WithBot ι) _ (Option.map b.val i) i := by
      cases i using WithBot.recBotCoe with
      | bot => exact le_rfl
      | coe i => exact WithBot.coe_le_coe.mpr (b.property i)
    have hn : Option.map b.val i ≠ j := (lt_of_le_of_lt hb h).ne
    have hn' : (i : Option ι) ≠ j := h.ne
    have zero (a c : Option ι) (h₁ : a.map b.val ≠ c) (h₂ : a ≠ c) :
        lowerMat b a c = 0 := by simp [lowerMat, h₁, h₂]
    exact zero i j hn hn'
  rw [Matrix.isUnit_iff_isUnit_det]
  change IsUnit M.det
  rw [Matrix.det_of_isLowerTriangular _ ht]
  suffices hu : ∀ s : Finset (Option ι), IsUnit (∏ i ∈ s, lowerMat b i i) from hu _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    refine IsUnit.mul ?_ ih
    by_cases h : i.map b.val = i <;> simp [lowerMat, h]

end Agreement
