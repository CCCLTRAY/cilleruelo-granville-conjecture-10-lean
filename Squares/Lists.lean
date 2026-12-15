import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite two-list systems and two elementary thinning lemmas. -/
namespace Squares
open Finset

/-- At most two residues at every full prime power. -/
def Two (M : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ M → (S.image fun x => x % p ^ M.factorization p).card ≤ 2

def Short (ε : ℝ) (M : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, (x : ℝ) < (M : ℝ) ^ (1 - ε)

lemma half {S : Finset ℕ} {f : ℕ → ℕ} {k : ℕ} (hc : (S.image f).card ≤ 2*k) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ (T.image f).card ≤ k := by
  by_cases h : (S.image f).card ≤ k
  · exact ⟨S, Subset.rfl, by omega, h⟩
  obtain ⟨A, ha, he⟩ := exists_subset_card_eq (le_of_not_ge h)
  let T := S.filter fun x => f x ∈ A
  let U := S.filter fun x => f x ∉ A
  have ht : T.image f ⊆ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2
  have hu : U.image f ⊆ S.image f \ A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hs,hf⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_image_of_mem f hs,hf⟩
  have e : T.card + U.card = S.card := card_filter_add_card_filter_not _
  by_cases b : S.card ≤ 2*T.card
  · exact ⟨T, filter_subset _ _, b, (card_le_card ht).trans he.le⟩
  refine ⟨U, filter_subset _ _, by omega, (card_le_card hu).trans ?_⟩
  rw [card_sdiff_of_subset ha]
  omega

lemma card_image_refine {T S : Finset ℕ} {f g h : ℕ → ℕ}
    (hm : ∀ x ∈ T, h x ∈ S) (he : ∀ x ∈ T, ∀ y ∈ T, g (h x) = g (h y) → f x = f y) :
    (T.image f).card ≤ (S.image g).card := by
  classical
  have hr : ∀ a ∈ T.image f, ∃ x ∈ T, f x = a := fun _ ha => mem_image.mp ha
  choose! u hu hv using hr
  apply card_le_card_of_injOn (fun a => g (h (u a)))
  · intro a ha
    exact mem_image_of_mem _ (hm _ (hu _ ha))
  · intro a ha b hb hab
    exact (hv _ ha).symm.trans ((he _ (hu _ ha) _ (hu _ hb) hab).trans (hv _ hb))

lemma thin_eight {S : Finset ℕ} {Y : ℝ} (hs : S.Nonempty)
    (hb : ∀ x ∈ S, (x : ℝ) < Y) :
    ∃ T ⊆ S, S.card ≤ 8*T.card ∧ ∀ x ∈ T, ∀ y ∈ T, 8*((x:ℝ)-y) < Y := by
  obtain ⟨s,hs⟩ := hs
  have hy : 0 < Y := (Nat.cast_nonneg s).trans_lt (hb s hs)
  let f (x : ℕ) := ⌊8*(x : ℝ)/Y⌋₊
  have hf (x) (hx : x ∈ S) : f x ∈ range 8 := by
    apply mem_range.mpr
    apply (Nat.floor_lt (by positivity : (0:ℝ) ≤ 8*x/Y)).mpr
    rw [div_lt_iff₀ hy]
    push_cast
    linarith [hb x hx]
  obtain ⟨j,_,hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (n := (S.card-1)/8) hf (by rw [card_range]; have := card_pos.mpr ⟨s,hs⟩; omega)
  refine ⟨_,filter_subset _ _,show S.card ≤ 8*(S.filter fun i => f i = j).card by omega,?_⟩
  intro x hx y hy'
  have h : f x = f y := (mem_filter.mp hx).2.trans (mem_filter.mp hy').2.symm
  have hx' : 8*(x:ℝ)/Y < f x + (1:ℝ) := Nat.lt_floor_add_one _
  rw [h] at hx'
  have he : (f y:ℝ) ≤ 8*y/Y := Nat.floor_le (by positivity)
  have hu := (div_lt_iff₀ hy).mp hx'
  have hv := (le_div_iff₀ hy).mp he
  linarith
end Squares
