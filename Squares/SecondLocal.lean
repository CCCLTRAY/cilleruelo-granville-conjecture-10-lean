import Squares.RootBounds
import Squares.SecondPositions

/-! Local estimates with the two exceptional residue classes of step 120 retained. -/
namespace Squares.Second

-- For p < 64 round up the costs 64/p (4096/p at 2), starting at the largest prime.
-- The two finite checks below verify every rounding and the monotonicity.
private def budget (i : ℕ) : ℕ :=
  if i ≤ 2 then 620975665152 else
  if i ≤ 3 then 303210774 else
  if i ≤ 5 then 14213005 else
  if i ≤ 7 then 1110391 else
  if i ≤ 11 then 121449 else
  if i ≤ 13 then 20874 else
  if i ≤ 17 then 4240 else
  if i ≤ 19 then 1126 else
  if i ≤ 23 then 334 else
  if i ≤ 29 then 120 else
  if i ≤ 31 then 54 else
  if i ≤ 37 then 26 else
  if i ≤ 41 then 15 else
  if i ≤ 43 then 9 else
  if i ≤ 47 then 6 else
  if i ≤ 53 then 4 else
  if i ≤ 59 then 3 else
  if i ≤ 61 then 2 else
  1

private theorem tail {i : ℕ} (hi : 64 ≤ i) : budget i = 1 := by
  simp (disch := omega) only [budget, ite_eq_right]

set_option maxRecDepth 4096 in
private theorem decreasing : Antitone budget := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases h : i < 64
  · have check : ∀ j : Fin 64, budget (j.val+1) ≤ budget j.val := by decide
    exact check ⟨i,h⟩
  rw [tail (by omega), tail (by omega)]

set_option maxRecDepth 4096 in
private theorem pay {p : ℕ} (hp : p.Prime) :
    (if p = 2 then 4 else 2)^6 * budget (p+1) ≤ budget p * p := by
  by_cases h : p < 64
  · have check : ∀ j : Fin 64, j.val.Prime →
        (if j.val = 2 then 4 else 2)^6 * budget (j.val+1) ≤ budget j.val * j.val := by decide
    exact check ⟨p,h⟩ hp
  rw [tail (by omega), tail (by omega), ite_eq_right (by omega)]
  omega

private theorem sixth_aux (q : ℕ) (a : ℤ) (hq : 0 < q) (hc : q.Coprime a.natAbs)
    (i : ℕ) (hi : q ≠ 1 → i ≤ q.minFac) :
    (roots q a).card^6 ≤ budget i * q := by
  induction q using Nat.strong_induction_on generalizing i with
  | h q ih =>
    by_cases he : q = 1
    · subst q
      have hb := decreasing (show i ≤ i+64 by omega)
      rw [tail (by omega)] at hb
      simpa using (Nat.pow_le_pow_left (root_one a) 6).trans (by simpa using hb : 1^6 ≤ budget i * 1)
    obtain ⟨k,m,eq,hm,hlt,hm',hmin,hc',hu⟩ := split_step hq he hc
    have hp := Nat.minFac_prime he
    have hpow : (roots (q.minFac^(k+1)) a).card ≤ if q.minFac = 2 then 4 else 2 := by
      split
      next e => rw [e] at hc' ⊢; exact binary_roots hc'
      next e => exact odd_prime_roots hp (by have := hp.two_le; omega) hc'
    have ht := ih m hlt hm hm' (q.minFac+1) hmin
    have hr := Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _ hpow)) 6
    rw [mul_pow] at hr
    apply hr.trans
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [← mul_assoc]
    conv_rhs => rw [eq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ ((pay hp).trans (Nat.mul_le_mul (decreasing (hi he))
      (Nat.le_self_pow (by omega : k+1 ≠ 0) _)))

theorem sixth {q : ℕ} {a : ℤ} (hq : 0 < q) (hc : q.Coprime a.natAbs) :
    (roots q a).card^6 ≤ 128^6*q :=
  (sixth_aux q a hq hc 2 (fun h => (Nat.minFac_prime h).two_le)).trans
    (Nat.mul_le_mul_right _ (by decide))

private theorem away35 {q : ℕ} {a : ℤ} (hq : 0 < q) (hc : q.Coprime a.natAbs)
    (he : q ≠ 1) (hl : 3 < q.minFac) :
    4*(roots q a).card^2 ≤ 3*q ∨ q = 5 := by
  obtain ⟨k,m,eq,hm,_,hm',hmin,hc',hu⟩ := split_step hq he hc
  have hp := Nat.minFac_prime he
  have h5 : 5 ≤ q.minFac := by
    by_contra! h
    rw [show q.minFac = 4 by omega] at hp
    exact (by decide : ¬Nat.Prime 4) hp
  have hs := Nat.pow_le_pow_left (hu.trans
    (Nat.mul_le_mul_right _ (odd_prime_roots hp (by omega) hc'))) 2
  rw [mul_pow] at hs
  by_cases h1 : m = 1
  · subst m
    have := Nat.pow_le_pow_left (root_one a) 2
    have := h5.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _)
    omega
  · have hb := large_primes m a hm hm' h1 (hl.trans (hmin h1))
    have hv := Nat.mul_le_mul_right m (h5.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _))
    rw [← eq] at hv
    omega

private theorem odd_classes {q : ℕ} {a : ℤ} (hq : 0 < q) (hc : q.Coprime a.natAbs)
    (ho : q ≠ 1 → 2 < q.minFac) :
    (roots q a).card^2 ≤ q ∨ q = 3 ∨ q = 15 := by
  by_cases he : q = 1
  · subst q; left; simpa using Nat.pow_le_pow_left (root_one a) 2
  rcases eq_or_lt_of_le (show 3 ≤ q.minFac from ho he) with h3|h3
  · obtain ⟨k,m,eq,hm,_,hm',hmin,hc',hu⟩ := split_step hq he hc
    have hs := Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_right _
      (odd_prime_roots (Nat.minFac_prime he) (ho he) hc'))) 2
    rw [mul_pow] at hs
    have hv := Nat.mul_le_mul_right m (h3.le.trans (Nat.le_self_pow (by omega : k+1 ≠ 0) _))
    rw [← eq] at hv
    by_cases h1 : m = 1
    · subst m; have := Nat.pow_le_pow_left (root_one a) 2; omega
    rcases away35 hm hm' h1 (by have := hmin h1; omega) with h|rfl
    · omega
    · have := large_primes 5 a hm hm' h1 (by have := hmin h1; omega)
      have hd : 5 ∣ q := ⟨_, by rw [eq, mul_comm]⟩
      omega
  · have := large_primes q a hq hc he h3
    omega

private theorem odd_coefficient {q : ℕ} {a : ℤ} (hq : 0 < q) (hc : q.Coprime a.natAbs)
    (ho : q ≠ 1 → 2 < q.minFac) : 3*(roots q a).card^2 ≤ 4*q := by
  rcases odd_bound q a hq hc ho with h|⟨h,h'⟩
  · omega
  · have := Nat.pow_le_pow_left h' 2
    omega

/-- Discarding both exceptional steps leaves squared coefficient at most two. -/
theorem gap {q : ℕ} {a : ℤ} (hq : 0 < q) (hc : q.Coprime a.natAbs) :
    3*(roots q a).card^2 ≤ 8*q ∧
    ((roots q a).card^2 ≤ 2*q ∨ q = 24 ∨ q = 120) := by
  by_cases ht : q ≠ 1 → 2 < q.minFac
  · have := odd_coefficient hq hc ht
    omega
  push Not at ht
  obtain ⟨he,h⟩ := ht
  have h2 := le_antisymm h (Nat.minFac_prime he).two_le
  obtain ⟨k,m,eq,hm,_,hm',hmin,hc',hu⟩ := split_step hq he hc
  rw [h2] at eq hc' hu hmin
  have hs := Nat.pow_le_pow_left hu 2
  rw [mul_pow] at hs
  have hm4 := odd_coefficient hm hm' hmin
  rcases binary_bound hc' with hb|⟨hb,hb'⟩
  · have hh := Nat.mul_le_mul hb hm4
    rw [← mul_left_comm, mul_left_comm (2^(k+1)) 4, ← eq] at hh
    omega
  · have hh := hs.trans (Nat.mul_le_mul_right _ hb')
    rw [hb] at eq
    have := odd_classes hm hm' hmin
    omega

set_option maxRecDepth 4096 in
theorem at120 {a : ℤ} (hc : Nat.Coprime 120 a.natAbs)
    (hr : 0 < (roots 120 a).card) : ∃ c r : ℤ, Base c ∧ a = c+120*r := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hr
  have h2 := unit_root hc Nat.prime_two (by decide) hx
  have h3 := unit_root hc Nat.prime_three (by decide) hx
  have h5 := unit_root hc Nat.prime_five (by decide) hx
  have ht : ∀ j : Fin 120, ¬2 ∣ j.val → ¬3 ∣ j.val → ¬5 ∣ j.val →
      (j.val:ℤ)^2%120 = 1 ∨ (j.val:ℤ)^2%120 = 49 := by decide
  have h1 : (x:ℤ)^2%120 = 1 ∨ (x:ℤ)^2%120 = 49 := ht ⟨x,(root_mem.mp hx).1⟩ h2 h3 h5
  have he := (Finset.mem_filter.mp hx).2
  norm_num at he
  exact ⟨a%120, a/120, by unfold Base; omega, by omega⟩

end Squares.Second
