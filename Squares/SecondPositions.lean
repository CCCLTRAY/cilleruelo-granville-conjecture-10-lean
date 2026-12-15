import Squares.Windows

/-! Square positions for the two progressions of step 120. -/
namespace Squares.Second
open Finset
open scoped Classical

/-- Representatives after removing square factors and translating the index. -/
def Base (c : ℤ) : Prop := c = 1 ∨ c = 49

/-- Positive square roots in increasing order, indexed from zero. -/
def u (c : ℤ) (i : ℕ) : ℤ :=
  30 * (i / 4 : ℕ) +
    if c = 1 then
      if i%4 = 0 then 1 else if i%4 = 1 then 11 else if i%4 = 2 then 19 else 29
    else
      if i%4 = 0 then 7 else if i%4 = 1 then 13 else if i%4 = 2 then 17 else 23

def H (c : ℤ) (i : ℕ) : ℤ := (u c i ^ 2 - c) / 120

variable {c : ℤ}

theorem root_bounds (c : ℤ) (i : ℕ) :
    15*(i:ℤ)+1 ≤ 2*u c i ∧ 2*u c i ≤ 15*(i:ℤ)+14 := by
  unfold u
  split_ifs <;> omega

theorem root_mono (c : ℤ) : StrictMono (u c) := by
  intro i j hij
  have := root_bounds c i
  have := root_bounds c j
  omega

theorem period (c : ℤ) (i : ℕ) : u c (i+4) = u c i + 30 := by
  unfold u
  rw [show (i+4)%4 = i%4 by omega, show (i+4)/4 = i/4+1 by omega]
  omega

private def digit (c x : ℤ) : Prop :=
  if c = 1 then x = 1 ∨ x = 11 ∨ x = 19 ∨ x = 29
  else x = 7 ∨ x = 13 ∨ x = 17 ∨ x = 23

set_option maxRecDepth 4096 in
private theorem residues (hc : Base c) (x : ℤ) :
    x^2 % 120 = c ↔ digit c (x%30) := by
  have table : ∀ j : Fin 120, (j.val:ℤ)^2 % 120 = c ↔ digit c (j.val%30) := by
    rcases hc with rfl | rfl <;> unfold digit <;> decide
  let j : Fin 120 := ⟨(x%120).toNat, by omega⟩
  have e : (j.val:ℤ) = x%120 := by unfold j; simp; omega
  have a := table j
  rw [e, sq, ← Int.mul_emod, ← sq, show x%120%30 = x%30 by omega] at a
  exact a

theorem identity (hc : Base c) (i : ℕ) : c + 120*H c i = u c i ^ 2 := by
  have e : u c i ^ 2 % 120 = c := by
    apply (residues hc _).mpr
    unfold digit u
    split_ifs <;> omega
  unfold H
  rcases hc with rfl | rfl <;> omega

theorem positions (hc : Base c) (n : ℤ) :
    (∃ x : ℤ, c + 120*n = x^2) ↔ ∃ i : ℕ, n = H c i := by
  constructor
  · rintro ⟨x,hx⟩
    let y : ℤ := ↑x.natAbs
    have hy : 0 ≤ y := Int.natCast_nonneg _
    have he : y^2 = c + 120*n := (Int.natAbs_sq _).trans hx.symm
    have hd : digit c (y%30) := (residues hc y).mp (by rw [he]; rcases hc with rfl|rfl <;> omega)
    let b := (y/30).toNat
    have hex : ∃ i, u c i = y := by
      unfold digit at hd
      by_cases h : c = 1
      · rw [ite_eq_left h] at hd
        rcases hd with e|e|e|e
        · exact ⟨4*b, by simp only [u, ite_eq_left h, b]; split_ifs <;> omega⟩
        · exact ⟨4*b+1, by simp only [u, ite_eq_left h, b]; split_ifs <;> omega⟩
        · exact ⟨4*b+2, by simp only [u, ite_eq_left h, b]; split_ifs <;> omega⟩
        · exact ⟨4*b+3, by simp only [u, ite_eq_left h, b]; split_ifs <;> omega⟩
      · rw [ite_eq_right h] at hd
        rcases hd with e|e|e|e
        · exact ⟨4*b, by simp only [u, ite_eq_right h, b]; split_ifs <;> omega⟩
        · exact ⟨4*b+1, by simp only [u, ite_eq_right h, b]; split_ifs <;> omega⟩
        · exact ⟨4*b+2, by simp only [u, ite_eq_right h, b]; split_ifs <;> omega⟩
        · exact ⟨4*b+3, by simp only [u, ite_eq_right h, b]; split_ifs <;> omega⟩
    obtain ⟨i,hi⟩ := hex
    have := identity hc i
    rw [hi,he] at this
    exact ⟨i, by omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,identity hc i⟩

theorem increasing (hc : Base c) : StrictMono (H c) := by
  intro i j hij
  have h : 0 ≤ u c i := by have := root_bounds c i; omega
  have hm := root_mono c hij
  nlinarith [identity hc i, identity hc j]

theorem first (hc : Base c) : H c 0 = 0 ∧ H c 1 = 1 ∧ H c 5 ≤ 15 := by
  rcases hc with rfl|rfl <;> decide

theorem index_bound (hc : Base c) (k : ℕ) : (k:ℤ) ≤ H c k := by
  induction k with
  | zero => rw [(first hc).1]; simp
  | succ k ih =>
    have he : H c k < H c (k+1) := increasing hc (by omega)
    omega

/-- Translating both endpoints by a full period increases their squared distance. -/
theorem span (hc : Base c) {i k : ℕ} (hi : 2 ≤ i) (hk : 225 ≤ k) :
    H c i + H c (k+1) ≤ H c (i+k) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i ≤ 5
    · have hl := (increasing hc).monotone hs
      have hu := (first hc).2.2
      have hr := (increasing hc).monotone (show k+2 ≤ i+k by omega)
      have hm : u c (k+1) + 1 ≤ u c (k+2) := root_mono c (by omega)
      have ha := root_bounds c (k+1)
      have hb : 900 ≤ u c (k+1) := by omega
      have ht : H c (k+1)+15 ≤ H c (k+2) := by
        nlinarith [identity hc (k+1), identity hc (k+2)]
      omega
    · let j := i-4
      have e : i = j+4 := by unfold j; omega
      have ha := ih j (by omega) (by omega)
      have hm := (root_mono c).monotone (show j ≤ j+k by omega)
      have hv := identity hc (j+4)
      have hw := identity hc (j+k+4)
      rw [period] at hv hw
      rw [e, show j+4+k = j+k+4 by omega]
      linarith [identity hc j, identity hc (j+k)]

end Squares.Second
