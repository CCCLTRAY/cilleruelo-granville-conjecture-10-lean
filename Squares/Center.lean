import Squares.Normalize
import Mathlib.Tactic.Ring

/-! Centering followed by a dyadic dilation. The modulus increases by the
same scale factor as the differences of the chosen roots. -/
namespace Squares
open Finset

lemma center {D B : ℕ} {T : Finset ℕ} (hu : D.Coprime B) (ho : ¬2 ∣ D)
    (hd : ∀ t ∈ T, t^2 ≡ B*t [MOD D]) :
    ∃ c : ℕ, D.Coprime c ∧ ∀ t ∈ T, (c+t)^2 ≡ c^2 [MOD D] := by
  let c := D/2 * B
  have hc : 2*c + B = D*B := by
    rw [show 2*c+B = (2*(D/2)+1)*B by unfold c; ring, show 2*(D/2)+1=D by omega]
  refine ⟨c,Nat.coprime_of_dvd ?_,?_⟩
  · intro p hp hpd hpc
    have h : p ∣ 2*c + B := hc ▸ (hpd.trans (Nat.dvd_mul_right _ _))
    have hpb := (Nat.dvd_add_right (hpc.trans (Nat.dvd_mul_left _ 2))).mp h
    exact hp.ne_one ((hu.coprime_dvd_left hpd).eq_one_of_dvd hpb)
  intro t ht
  calc
    (c+t)^2 = c^2 + (2*c*t+t^2) := by ring
    _ ≡ c^2 + (2*c*t+B*t) [MOD D] := ((hd t ht).add_left _).add_left _
    _ = D*(B*t)+c^2 := by rw [← add_mul,hc]; ring
    _ ≡ c^2 [MOD D] := Nat.ModEq.modulus_mul_add

lemma dilate {D c : ℕ} {T : Finset ℕ} (hd : 0 < D) (ho : ¬2 ∣ D)
    (hc : D.Coprime c) (ht : ∀ t ∈ T, (c+t)^2 ≡ c^2 [MOD D])
    {s : ℕ} (hs : s ∈ T) (k : ℕ) :
    let m := 2^(k+1)
    ∃ r : ℕ, D ≤ r ∧ r < 3*D ∧ (m*D).Coprime (r^2) ∧
      ∀ t ∈ T, s ≤ t → D ∣ (t-s)*(2*r+m*(t-s)) := by
  intro m
  let u := m*(c+s)
  let r := D+u%(2*D)
  have hr : r ≡ m*(c+s) [MOD D] := by
    unfold r
    rw [Nat.ModEq,Nat.add_mod_left,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left D 2)]
  have he : ¬2 ∣ r := by
    have h2 : 2 ∣ m := dvd_pow_self 2 (by omega : k+1 ≠ 0)
    have hu : 2 ∣ u := dvd_mul_of_dvd_left h2 _
    have hv : 2 ∣ u%(2*D) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 D)]
      exact Nat.mod_eq_zero_of_dvd hu
    exact fun h => ho ((Nat.dvd_add_left hv).mp h)
  have hmd : m.Coprime D := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left _
  have hr2 : r^2 ≡ (m*c)^2 [MOD D] := by
    refine (hr.pow 2).trans ?_
    rw [mul_pow,mul_pow]
    exact (ht s hs).mul_left _
  have hcr : D.Coprime (r^2) := by
    apply Nat.Coprime.symm
    rw [Nat.coprime_iff_gcd_eq_one,hr2.gcd_eq]
    exact (hmd.mul_left hc.symm).pow_left _
  have hmr : m.Coprime (r^2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr he).pow_left _).pow_right _
  refine ⟨r,Nat.le_add_right _ _,?_,hmr.mul_left hcr,?_⟩
  · have := Nat.mod_lt u (by positivity : 0 < 2*D)
    unfold r; omega
  intro t h hst
  have h1 : r+m*(t-s) ≡ m*(c+t) [MOD D] := by
    refine (hr.add_right _).trans ?_
    rw [← mul_add,add_assoc,Nat.add_sub_of_le hst]
  have h2 : (r+m*(t-s))^2 ≡ r^2 [MOD D] := by
    refine (h1.pow 2).trans (Nat.ModEq.trans ?_ hr2.symm)
    rw [mul_pow,mul_pow]
    exact (ht t h).mul_left _
  rw [show (r+m*(t-s))^2 = r^2+m*((t-s)*(2*r+m*(t-s))) by ring] at h2
  have h3 := Nat.ModEq.add_left_cancel' (a:=m*((t-s)*(2*r+m*(t-s)))) (b:=0) (r^2)
    (by simpa only [add_zero] using h2 : r^2+m*((t-s)*(2*r+m*(t-s))) ≡ r^2+0 [MOD D])
  exact hmd.symm.dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp h3)

end Squares
