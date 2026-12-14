import Moments
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp

/-!
# Squarefree products of coprime blocks

For a fixed step divisible by 1,...,4n the small primes never occur.
We count the forbidden shifts for larger primes and use a telescoping sum.
-/
noncomputable section
namespace Moments
open Finset
variable {n R : ℕ}

def bad (R b T p : ℕ) (i : Fin n) := (range T).filter fun t =>
  p.Prime ∧ p ^ 2 ∣ moduli n (1 + (b+t) * R) R i

/-- At most one forbidden class modulo p². -/
lemma bad_count (R b T p : ℕ) (i : Fin n) :
    (bad R b T p i).card ≤ T / (p^2) + 1 := by
  let q := p ^ 2
  rw [← card_range (T / (p^2) + 1)]
  apply card_le_card_of_injOn (fun t => t / q)
  · intro t ht
    have h := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
  · intro t ht u hu htu
    obtain ⟨hp, h⟩ := (mem_filter.mp ht).2
    have h' := (mem_filter.mp hu).2.2
    have hc : q.Coprime R :=
      (hp.coprime_iff_not_dvd.mpr (large_prime hp rfl ((dvd_pow_self p
        (by decide : 2 ≠ 0)).trans h))).pow_left _
    have hm := (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h').symm
    unfold moduli at hm
    have h1 := (Nat.ModEq.refl _).add_right_cancel hm
    have h2 := (Nat.ModEq.refl _).add_left_cancel h1
    have h3 := Nat.ModEq.cancel_right_of_coprime hc h2
    have h4 : t % q = u % q := (Nat.ModEq.refl b).add_left_cancel h3
    change t / q = u / q at htu
    exact (Nat.div_add_mod t q).symm.trans (by rw [h4, htu, Nat.div_add_mod])

private lemma tail (K T L : ℕ) (hK : 0 < K) :
    (↑(∑ j ∈ range L, (T / ((K+j+1)^2) + 1) : ℕ) : ℝ) ≤ (T : ℝ)/K + L := by
  suffices h : (↑(∑ j ∈ range L, (T / ((K+j+1)^2) + 1) : ℕ) : ℝ) ≤
      (T : ℝ)/K + L - T / ((K : ℝ) + L) from
    h.trans (sub_le_self _ (by positivity))
  rw [Nat.cast_sum]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    have hd : (↑(T / ((K + L + 1)^2) : ℕ) : ℝ) ≤
        (T : ℝ) / ((K : ℝ) + L) - T / ((K : ℝ) + L + 1) := by
      refine Nat.cast_div_le.trans ?_
      push_cast
      have h : 0 < (K : ℝ) + L := by positivity
      field_simp
      nlinarith
    rw [← add_assoc (K : ℝ) _ _]
    linarith

/-- With T = U² shifts, a prime square divisor comes from p ≤ 2RU.
The union bound costs at most T/4 + 2nRU < T. -/
lemma squarefree_shift (hn : 0 < n) (hR : 0 < R)
    (hdiv : ∀ k, 0 < k → k ≤ 4*n → k ∣ R) (b : ℕ) :
    ∃ t ≥ b, Squarefree (modulus n (1 + t * R) R) := by
  let U := 8*n*R + b + n + 1
  let T := U^2
  let L := 2*R*U
  let K := 4*n
  have hU : 0 < U := by unfold U; omega
  have hK : 0 < K := by unfold K; omega
  let V (i : Fin n) := (range L).biUnion fun j => bad R b T (K+j+1) i
  have hV (i : Fin n) : (↑(V i).card : ℝ) ≤ (T : ℝ)/K + L := by
    apply le_trans _ (tail K T L hK)
    apply Nat.cast_le.mpr
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => bad_count _ _ _ _ _)
  have htot : (univ.biUnion V).card < (range T).card := by
    rw [card_range]
    have h := sum_le_sum (s := univ) fun i _ => hV i
    rw [← Nat.cast_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine card_biUnion_le.trans_lt (Nat.cast_lt (α := ℝ) |>.mp (h.trans_lt ?_))
    have hx : 8*(n : ℝ)*R ≤ U := by exact_mod_cast (show 8*n*R ≤ U by unfold U; omega)
    have hu : (0 : ℝ) < U := by exact_mod_cast hU
    have ht : (n : ℝ) * ((T : ℝ)/K) = (T : ℝ)/4 := by
      unfold K
      push_cast
      field_simp
    rw [mul_add, ht]
    unfold T L
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hx hu.le, sq_pos_of_pos hu]
  obtain ⟨t, ht, hv⟩ := exists_mem_notMem_of_card_lt_card htot
  let A := 1 + (b+t) * R
  refine ⟨b+t, Nat.le_add_right _ _, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p hp hp2
  have hpm := (dvd_mul_right p p).trans hp2
  obtain ⟨i, hi⟩ := prime_block hp hpm
  have hc := block_coprime (n := n) (R := R) (A := A) (t := b+t) rfl
    (fun k hk hkn => hdiv k hk (by omega)) i
  have hq : p^2 ∣ moduli n A R i := by
    apply ((Nat.Coprime.of_dvd_left hi hc).pow_left _).dvd_of_dvd_mul_right
    rw [factor, sq]
    exact hp2
  have hk : K < p := by
    by_contra! h
    exact large_prime hp rfl hi (hdiv _ hp.pos h)
  have hUpper : p ≤ L := by
    have ht' : t < U^2 := mem_range.mp ht
    have hb : b + i.val ≤ U := by have := i.isLt; unfold U; omega
    have hsu : b+t+i.val ≤ 2*U^2 := by nlinarith
    have hq' := Nat.le_of_dvd (show 0 < moduli n A R i by unfold moduli A; omega) hq
    have hsq : p^2 ≤ L^2 := by
      have hu := Nat.mul_le_mul_right R hsu
      have hru : R * U^2 ≤ R^2 * U^2 := Nat.mul_le_mul_right _ (by nlinarith)
      have hpos : 1 ≤ R * U^2 := Nat.succ_le_of_lt (by positivity)
      unfold L
      unfold moduli A at hq'
      nlinarith only [hu, hru, hpos, hq']
    nlinarith
  obtain ⟨j, hj⟩ : ∃ j, p = K+j+1 := ⟨p-K-1, by omega⟩
  apply hv
  refine mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), ?_⟩⟩
  rw [← hj]
  exact mem_filter.mpr ⟨ht, hp, hq⟩

end Moments
