import Agreement
import CG10Full

noncomputable section
namespace Agreement
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Gauge hiding height
open Fintype (card)
open CG10
variable {ι : Type} [LinearOrder ι] [Fintype ι]

private theorem bound [Nontrivial ι] (d η : ℝ) (he : 0 < η)
    (hk : d + 4 ≤ card ι * η) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ H : ℝ, 1 ≤ H → ∀ (S : Finset ℕ) (w : ℕ → ℕ),
      (∀ y ∈ S, (y : ℝ) ≤ H) → (∀ y ∈ S, w y ∣ m) →
      budget S w m ≤ d * Real.log m →
      (∀ y ∈ S, H * (m : ℝ) ^ η ≤ (w y : ℝ)) → S.card ≤ N := by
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
  obtain ⟨P,hP,hd,h⟩ := (uniformFormsBound (Option ι) (Basis ι)).2 (Option (ι × ι)) pick (.inl idF) changeBasis E hE
  obtain ⟨C,hC⟩ := h 1 one_pos
  let R := C * cost 1 ℚ
  refine ⟨max (chart P * sep ι).totalDegree (⌈Real.exp R⌉₊ + 1), ?_⟩
  intro m hm H hH S w hS hw hbudget hagree
  by_cases hsmall : S.card ≤ (chart P * sep ι).totalDegree
  · exact hsmall.trans (le_max_left _ _)
  obtain ⟨x,hx,ha,hp⟩ := grid hP hd S (lt_of_not_ge hsmall)
  obtain ⟨sel,hsel⟩ := integrated hm hw hx ha
  have hlf := hC ℚ (vals x) hp ha (recover x) sel
  rw [hf] at hlf
  have hmp : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hHm : H ≤ m := by
    let i : ι := Classical.arbitrary ι
    have hwi : (w (x i) : ℝ) ≤ m := Nat.cast_le.mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (hw _ (hx i)))
    exact (le_mul_of_one_le_right (zero_le_one.trans hH)
      (Real.one_le_rpow h1 he.le)).trans ((hagree _ (hx i)).trans hwi)
  have hh := ht_le x hH (fun i => hS _ (hx i))
  have hl := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ card ι + 2 by positivity)
  have hlog : Real.log (m : ℝ) ≤ R := by
    have hlo (i : ι) : Real.log H + η * Real.log (m : ℝ) ≤ Real.log (w (x i) : ℝ) := by
      have hHp : 0 < H := zero_lt_one.trans_le hH
      have h := Real.log_le_log (by positivity) (hagree _ (hx i))
      rwa [Real.log_mul hHp.ne' (Real.rpow_pos_of_pos hmp η).ne', Real.log_rpow hmp] at h
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlo i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    change _ ≤ mean (fun v => ∑ i, lam (vals x) v (pick (sel v) i)) - _ at hsel
    have hx1 := mul_le_mul_of_nonneg_right hk (Real.log_natCast_nonneg m)
    have hx2 := Real.log_le_log (zero_lt_one.trans_le hH) hHm
    unfold R
    linarith only [hl, hlf, hsel, hsum, hbudget, hx1, hx2]
  have hmb : m ≤ ⌈Real.exp R⌉₊ := by
    have hmr := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hmp] at hmr
    exact_mod_cast hmr.trans (Nat.le_ceil (Real.exp R))
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro y hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp ((hS _ hy).trans hHm)))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact hcard.trans ((Nat.succ_le_succ hmb).trans (le_max_right _ _))

/-- Weighted partial agreement on a translated interval. The budget counts
each residue only among the points claiming credit at the given level. -/
theorem weighted (d η : ℝ) (he : 0 < η) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ H : ℝ, 1 ≤ H → ∀ (S : Finset ℕ) (w : ℕ → ℕ),
      (∀ y ∈ S, (y : ℝ) ≤ H) → (∀ y ∈ S, w y ∣ m) →
      budget S w m ≤ d * Real.log m →
      (∀ y ∈ S, H * (m : ℝ) ^ η ≤ (w y : ℝ)) → S.card ≤ N := by
  let k := ⌈(d + 4) / η⌉₊
  apply bound (ι := Fin (k + 2)) d η he
  rw [Fintype.card_fin]
  have hc : d + 4 ≤ (k : ℝ) * η := (div_le_iff₀ he).mp (Nat.le_ceil _)
  push_cast
  linarith

#print axioms weighted

/-- The logarithmic sum in Theorem 1. The weight at x is a divisor of m,
so its p-exponent ranges freely from zero to vₚ(m). -/
def intervalBudget (I : Finset ℤ) (w : ℤ → ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors, (↑(∑ j ∈ Finset.range (m.factorization p),
    ((I.filter fun x => j < (w x).factorization p).image
      fun x => x % (↑(p ^ (j+1) : ℕ) : ℤ)).card) : ℝ) * Real.log p

/-- Theorem 1, counting just the qualifying points on an arbitrary interval.
The budget may be computed on the whole interval. -/
theorem interval (d η : ℝ) (he : 0 < η) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ (a : ℤ) (H : ℕ), 0 < H → ∀ w : ℤ → ℕ,
      (∀ y ∈ Finset.Ico a (a + H), w y ∣ m) →
      intervalBudget (Finset.Ico a (a + H)) w m ≤ d * Real.log m →
      ((Finset.Ico a (a + H)).filter fun y =>
        (H : ℝ) * (m : ℝ) ^ η ≤ (w y : ℝ)).card ≤ N := by
  obtain ⟨N, hN⟩ := weighted d η he
  refine ⟨N, ?_⟩
  intro m hm a H hH w hw hb
  let I := Finset.Ico a (a + H)
  let S := I.filter fun y => (H : ℝ) * (m : ℝ) ^ η ≤ (w y : ℝ)
  let f (y : ℤ) := (y - a).toNat
  let v (x : ℕ) := w (a + x)
  have eq (y : ℤ) (hy : y ∈ S) : (f y : ℤ) = y - a :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1)
  have hw' (y : ℤ) (hy : y ∈ S) : v (f y) = w y := by simp [v, eq y hy]
  have hinj : Set.InjOn f ↑S := by
    intro y hy z hz hyz
    have h := eq y hy
    rw [hyz, eq z hz] at h
    omega
  change S.card ≤ N
  rw [← Finset.card_image_of_injOn hinj]
  apply hN m hm H (by exact_mod_cast hH) (S.image f) v
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).2
    have h : f y ≤ H := by unfold f; omega
    exact_mod_cast h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hw' y hy]
    exact hw y (Finset.mem_filter.mp hy).1
  · refine le_trans ?_ hb
    unfold budget intervalBudget
    apply Finset.sum_le_sum
    intro p _
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (Real.log_natCast_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    let q := p ^ (j + 1)
    let T := (I.filter fun y => j < (w y).factorization p).image fun y => y % (q : ℤ)
    refine le_trans (b := (T.image fun t => ((t-a) % (q : ℤ)).toNat).card)
      (Finset.card_le_card ?_) Finset.card_image_le
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz', ht⟩ := Finset.mem_filter.mp hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    rw [hw' y hy] at ht
    refine Finset.mem_image.mpr ⟨y % (q : ℤ), Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, ht⟩), ?_⟩
    change ((y % (q : ℤ) - a) % (q : ℤ)).toNat = f y % q
    rw [Int.emod_sub_emod, ← eq y hy, ← Int.natCast_emod, Int.toNat_natCast]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hw' y hy]
    exact (Finset.mem_filter.mp hy).2

#print axioms interval
end Agreement
