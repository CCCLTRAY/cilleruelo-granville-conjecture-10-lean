import Squares.SecondPositions

namespace Squares.Second
open Finset
open scoped Classical

variable {c : ℤ} {N k : ℕ}

theorem block (hc : Base c) {r : ℤ} :
    k+1 ≤ Q N 120 (c+120*r) ↔ ∃ i, r ≤ H c i ∧ H c (i+k) < r+N := by
  apply block_of_positions (increasing hc) (index_bound hc)
  intro N n r
  rw [mem_hits, show c+120*r+120*(n:ℤ) = c+120*(r+n) by ring, positions hc]

theorem at_zero (hc : Base c) :
    k+1 ≤ Q N 120 c ↔ H c k < N := by
  have b := block (N:=N) (k:=k) hc (r:=0)
  simp only [mul_zero, add_zero, zero_add] at b
  rw [b]
  constructor
  · rintro ⟨i,_,hi⟩
    exact lt_of_le_of_lt ((increasing hc).monotone (show k ≤ i+k by omega)) hi
  · exact fun h => ⟨0,(first hc).1.ge,by simpa⟩

/-- All maximizing shifts for one of the two bases at the specified plateau. -/
def Tie (c : ℤ) (N k : ℕ) (r : ℤ) : Prop :=
  (H c k - N + 1 ≤ r ∧ r ≤ 0) ∨ (r = 1 ∧ (N:ℤ) = H c (k+1))

private theorem fit (hc : Base c) (hk : 225 ≤ k) (hu : (N:ℤ) ≤ H c (k+1)) (r : ℤ) :
    k+1 ≤ Q N 120 (c+120*r) ↔ Tie c N k r := by
  rw [block hc]
  unfold Tie
  obtain ⟨h0,h1,-⟩ := first hc
  constructor
  · rintro ⟨i, hi, hu'⟩
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl|rfl|hl
    · rw [zero_add] at hu'; omega
    · rw [Nat.add_comm 1] at hu'; omega
    · have := span hc hl hk; omega
  · rintro (⟨lo, up⟩|⟨rfl, e⟩)
    · exact ⟨0, by omega, by rw [zero_add]; omega⟩
    · exact ⟨1, by omega, by rw [Nat.add_comm 1]; omega⟩

theorem windows (hc : Base c) (hk : 225 ≤ k) (lo : H c k < N) (hi : (N:ℤ) ≤ H c (k+1))
    (r : ℤ) : Q N 120 (c+120*r) ≤ k+1 ∧ (Q N 120 (c+120*r) = k+1 ↔ Tie c N k r) ∧
      Q N 120 c = k+1 := by
  have hh : H c (k+1) < H c (k+1+1) := increasing hc (by omega)
  have hf := fit hc (k := k+1) (by omega) (hi.trans hh.le) r
  unfold Tie at hf
  have hr : Q N 120 (c+120*r) ≤ k+1 := by omega
  have e := (at_zero hc).mpr lo
  have f := (at_zero (N:=N) (k:=k+1) hc).not.mpr hi.not_gt
  have ht := fit hc hk hi r
  exact ⟨hr, ⟨fun h => ht.mp h.ge, fun h => le_antisymm hr (ht.mpr h)⟩, by omega⟩

theorem bracket (hc : Base c) (hn : 0 < N) :
    ∃ k, H c k < N ∧ (N:ℤ) ≤ H c (k+1) ∧ Q N 120 c = k+1 := by
  have hp : 0+1 ≤ Q N 120 c := (at_zero hc).mpr (by rw [(first hc).1]; omega)
  let k := Q N 120 c - 1
  refine ⟨k,(at_zero hc).mp (by unfold k; omega),?_,by unfold k; omega⟩
  exact le_of_not_gt fun h => (show ¬k+1+1 ≤ Q N 120 c by unfold k; omega) ((at_zero hc).mpr h)

theorem large_index (hc : Base c) (hn : 2^72 ≤ N) (hi : (N:ℤ) ≤ H c (k+1)) :
    225 ≤ k := by
  have h225 : H c 225 < 2^72 := by rcases hc with rfl|rfl <;> decide
  by_contra! he
  have := (increasing hc).monotone (show k+1 ≤ 225 by omega)
  omega

/-- Squared, integral form of the error bound one. -/
theorem close (hc : Base c) (hn : 0 < N) :
    15*(Q N 120 c - 1)^2 < 32*N ∧ 32*N ≤ 15*(Q N 120 c + 1)^2 := by
  obtain ⟨k,lo,hi,e⟩ := bracket hc hn
  have hl := identity hc k
  have hr := identity hc (k+1)
  have hcl : 0 < c ∧ c < 120 := by rcases hc with rfl|rfl <;> omega
  obtain ⟨h1,-⟩ := root_bounds c k
  obtain ⟨h2,h3⟩ := root_bounds c (k+1)
  have h4 : 15*(k:ℤ) ≤ 2*u c k := by omega
  have h5 : 2*u c (k+1) ≤ 15*((k:ℤ)+2) := by omega
  rw [e, Nat.add_sub_cancel]
  have a : 15*(k:ℤ)^2 < 32*(N:ℤ) := by
    have hu : c+120*H c k < 120*(N:ℤ) := by omega
    nlinarith [pow_le_pow_left₀ (by positivity) h4 2]
  have b : 32*(N:ℤ) ≤ 15*((k:ℤ)+1+1)^2 := by
    nlinarith [pow_le_pow_left₀ (by omega) h5 2]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b⟩

theorem benchmark (hc : Base c) (hn : 2^72 ≤ N) :
    21*N < 10*(Q N 120 c)^2 := by
  obtain ⟨k,-,hi,e⟩ := bracket hc (by omega : 0 < N)
  have hk := large_index hc hn hi
  have := (close hc (by omega : 0 < N)).2
  rw [e] at this ⊢
  nlinarith [Nat.mul_le_mul_left (k+225) hk]

/-- The first class wins at a jump of index 4s, and the other at index 4s+2. -/
theorem jumps (s : ℕ) :
    H 49 (4*s) - H 1 (4*s) = 3*(s:ℤ) ∧
    H 1 (4*s+2) - H 49 (4*s+2) = (s:ℤ)+1 := by
  have a := identity (show Base 1 from Or.inl rfl) (4*s)
  have b := identity (show Base 49 from Or.inr rfl) (4*s)
  have d := identity (show Base 1 from Or.inl rfl) (4*s+2)
  have e := identity (show Base 49 from Or.inr rfl) (4*s+2)
  norm_num [u, show 4*s/4 = s by omega, show (4*s+2)/4 = s by omega,
    show 4*s%4 = 0 by omega, show (4*s+2)%4 = 2 by omega] at a b d e
  constructor <;> linarith

end Squares.Second
