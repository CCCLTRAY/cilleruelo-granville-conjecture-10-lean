import Squares.Lists
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/-! Normalize an arbitrary two-list configuration to a split quadratic with
unit discriminant, without changing its cardinality. -/
namespace Squares
open Finset

/-- Cancelling a scale at the full p-primary parts of both moduli. -/
private lemma cancel {g D p x y : ℕ} (hg : 0 < g) (hD : D ≠ 0) (hp : p.Prime)
    (h : g*x ≡ g*y [MOD p ^ (g*D).factorization p]) :
    x ≡ y [MOD p ^ D.factorization p] := by
  rw [Nat.factorization_mul hg.ne' hD, Finsupp.add_apply,pow_add] at h
  have hm (u : ℕ) : g*u = p ^ g.factorization p * (ordCompl[p] g * u) := by
    rw [← mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
  rw [hm x, hm y] at h
  exact Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_ordCompl hp hg.ne').pow_left _)
    (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) h)

lemma normalize {M : ℕ} {ε : ℝ} {S : Finset ℕ} (hm : M ≠ 0)
    (he : 0 < ε) (hs : S.Nonempty) (hb : Short ε M S) (ht : Two M S) :
    ∃ (D : ℕ) (T : Finset ℕ), D ≠ 0 ∧ T.card = S.card ∧ 0 ∈ T ∧ Short ε D T ∧
      Two D T ∧ (∀ p : ℕ, p.Prime → p ∣ D → ∃ x ∈ T, ¬p ∣ x) ∧
      ((S.image fun x => x % (2 ^ M.factorization 2)).card ≤ 1 → ¬ 2 ∣ D) := by
  let z := S.min' hs
  have hz : z ∈ S := min'_mem _ _
  let g := M.gcd (S.gcd fun x => x-z)
  have hgm : g ∣ M := Nat.gcd_dvd_left _ _
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgm (Nat.pos_of_ne_zero hm)
  let D := M / g
  have hD : g*D = M := Nat.mul_div_cancel' hgm
  have hd : D ≠ 0 := by intro h; rw [h,mul_zero] at hD; exact hm hD.symm
  let f (x : ℕ) := (x-z)/g
  let T := S.image f
  have hfx (x) (hx : x ∈ S) : g*f x = x-z :=
    Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd hx))
  have hx (x) (h : x ∈ S) : z+g*f x = x := by
    rw [hfx x h,Nat.add_sub_of_le (min'_le _ _ h)]
  have hmem (t) (h : t ∈ T) : z+g*t ∈ S := by
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp h
    rwa [hx x hxs]
  have h0 : 0 ∈ T := mem_image.mpr ⟨z,hz,by simp [f]⟩
  have hproj (p : ℕ) (hp : p.Prime) :
      (T.image fun x => x % (p^D.factorization p)).card ≤
        (S.image fun x => x % (p^M.factorization p)).card := by
    apply card_image_refine (h:=fun x => z+g*x) hmem
    intro x _ y _ hxy
    apply cancel hg hd hp
    rw [hD]
    exact Nat.ModEq.add_left_cancel' z hxy
  have hunit (p : ℕ) (hpr : p.Prime) (hp : p ∣ D) : ∃ x ∈ T, ¬p ∣ x := by
    by_contra! h
    have hu : g*p ∣ g := by
      apply Nat.dvd_gcd
      · rw [← hD]; exact Nat.mul_dvd_mul_left _ hp
      · apply Finset.dvd_gcd
        intro x hxs
        rw [← hfx x hxs]
        exact Nat.mul_dvd_mul_left _ (h _ (mem_image_of_mem f hxs))
    have := Nat.le_of_dvd hg hu
    nlinarith [show 2 ≤ p from hpr.two_le]
  refine ⟨D,T,hd,card_image_of_injOn ?_,h0,?_,?_,hunit,?_⟩
  · intro x hx' y hy' hxy
    rw [← hx x hx',← hx y hy',hxy]
  · intro t ht'
    have h1 := hb _ (hmem _ ht')
    rw [← hD,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h1
    have h2 : (g:ℝ)^(1-ε) ≤ (g:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (g:ℝ) by exact_mod_cast hg)
        (show 1-ε ≤ 1 by linarith)
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg g)
    exact (le_add_of_nonneg_left (Nat.cast_nonneg z)).trans_lt
      (h1.trans_le (mul_le_mul_of_nonneg_right h2 (by positivity)))
  · intro p hp hpd
    exact (hproj p hp).trans (ht p hp (hpd.trans (hD ▸ Nat.dvd_mul_left D g)))
  · intro htwo h2
    obtain ⟨x,hxt,hpx⟩ := hunit 2 Nat.prime_two h2
    apply hpx
    have hq := card_le_one.mp ((hproj 2 Nat.prime_two).trans htwo)
    have e : x ≡ 0 [MOD 2^D.factorization 2] :=
      hq _ (mem_image_of_mem _ hxt) _ (mem_image_of_mem _ h0)
    exact dvd_trans (dvd_pow_self 2 (Nat.prime_two.factorization_pos_of_dvd hd h2).ne')
      (Nat.modEq_zero_iff_dvd.mp e)

lemma split_data {D : ℕ} {T : Finset ℕ} (hd : D ≠ 0) (h0 : 0 ∈ T)
    (ht : Two D T) (hu : ∀ p : ℕ, p.Prime → p ∣ D → ∃ x ∈ T, ¬p ∣ x) :
    ∃ B : ℕ, D.Coprime B ∧ ∀ x ∈ T, x^2 ≡ B*x [MOD D] := by
  have hp (p) (h : p ∈ D.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have hpd (p) (h : p ∈ D.primeFactors) := (Nat.mem_primeFactors.mp h).2.1
  choose! b hb hnb using (show ∀ p ∈ D.primeFactors, ∃ x ∈ T, ¬p ∣ x from
    fun p h => hu p (hp p h) (hpd p h))
  let v (p : ℕ) := p^D.factorization p
  obtain ⟨B,hB⟩ := Nat.chineseRemainderOfFinset b v D.primeFactors
    (fun p h => pow_ne_zero _ (hp p h).ne_zero)
    (fun p h q h' hn => (((Nat.coprime_primes (hp p h) (hp q h')).mpr hn).pow_left _).pow_right _)
  have hdiv (p) (h : p ∈ D.primeFactors) : p ∣ v p :=
    dvd_pow_self p ((hp p h).factorization_pos_of_dvd hd (hpd p h)).ne'
  refine ⟨B,Nat.coprime_of_dvd ?_,?_⟩
  · intro p h h' hdv
    have hmem := Nat.mem_primeFactors.mpr ⟨h,h',hd⟩
    exact hnb p hmem (((hB p hmem).dvd_iff (hdiv p hmem)).mp hdv)
  intro x hx
  have hall (p) (h : p ∈ D.primeFactors) : x^2 ≡ B*x [MOD v p] := by
    let A := T.image fun y => y % v p
    have hmem (y) (h : y ∈ T) : y % v p ∈ A := mem_image_of_mem _ h
    have hn : b p % v p ≠ 0 % v p := fun e => hnb p h
      ((hdiv p h).trans (Nat.modEq_zero_iff_dvd.mp e))
    have he : ({b p % v p,0 % v p} : Finset ℕ) = A := by
      refine eq_of_subset_of_card_le (by
        simp only [insert_subset_iff,singleton_subset_iff]
        exact ⟨hmem _ (hb p h),hmem _ h0⟩) ?_
      rw [card_pair hn]
      exact ht p (hp p h) (hpd p h)
    have hm := hmem _ hx
    rw [← he,mem_insert,mem_singleton] at hm
    rw [sq]
    rcases hm with h1|h1
    · exact (Nat.ModEq.trans h1 (hB p h).symm).mul_right _
    · have hh : x ≡ 0 [MOD v p] := h1
      simpa using (hh.mul_left x).trans (by simpa using (hh.mul_left B).symm :
        x*0 ≡ B*x [MOD v p])
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp' hk
  by_cases h : k = 0
  · simp [h]
  have hm := Nat.mem_primeFactors.mpr ⟨hp',(dvd_pow_self p h).trans hk,hd⟩
  exact Int.natCast_dvd.mp ((hall p hm).of_dvd ((hp'.pow_dvd_iff_dvd_ordProj hd).mp hk)).dvd

end Squares
