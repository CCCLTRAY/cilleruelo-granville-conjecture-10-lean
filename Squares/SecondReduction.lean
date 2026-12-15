import Squares.SecondLocal
import Squares.SecondWindows

/-! Reduction to the step 120. We keep the length N fixed during descent,
including when the progression being tested becomes shorter. -/
namespace Squares.Second

/-- All square multiples of all shifts of both candidates. -/
def Model (q : ℕ) (a : ℤ) : Prop :=
  ∃ (z : ℕ) (c r : ℤ), 0 < z ∧ Base c ∧ q = z^2*120 ∧ a = (z:ℤ)^2*(c+120*r)

private theorem error {N q r : ℕ} (hn : 2^72 ≤ N) (hq : q ≤ N^2)
    (hr : r^6 ≤ 128^6*q) : 1024*r^2 ≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    (1024*r^2)^3 = 1024^3*r^6 := by ring
    _ ≤ 1024^3*(128^6*N^2) := Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_left _ hq))
    _ = 2^72*N^2 := by ring
    _ ≤ N*N^2 := Nat.mul_le_mul_right _ hn
    _ = N^3 := by ring

private theorem loss {N r t : ℕ} (he : 1024*r^2 ≤ N) (ht : r^2*t^2 ≤ 2*N) :
    10*(r*(t+1))^2 ≤ 21*N := by
  have hu : 45*(r*t+r)^2 ≤ 46*(r*t)^2+2070*r^2 := by
    exact_mod_cast (show 45*((r:ℤ)*t+r)^2 ≤ 46*((r:ℤ)*t)^2+2070*(r:ℤ)^2 by
      nlinarith [sq_nonneg ((r:ℤ)*t-45*r)])
  rw [mul_pow] at hu
  rw [mul_add,mul_one]
  omega

/-- A progression beating the third coefficient and the error allowance must
have full (not halved) length and belong to the second family, unless it
was in the first family to begin with. -/
theorem detect {N L : ℕ} (hn : 2^72 ≤ N) (hl : L^2 ≤ N) (height : Height 2 1 L)
    (q n : ℕ) (a : ℤ) (hq : 0 < q) (hn' : n ≤ N)
    (away : 2*n ≤ N+2 ∨ ¬ Family q a) (high : 21*N < 10*(Q n q a)^2) :
    N+2 < 2*n ∧ Model q a := by
  induction q using Nat.strong_induction_on generalizing n a with
  | h q ih =>
    have hL : L < Q n q a := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    by_cases hc : q.Coprime a.natAbs
    · have hq' : q ≤ N^2 := by
        have hu := height n q a hq hc hL
        rw [one_mul] at hu
        exact hu.trans (Nat.pow_le_pow_left hn' 2)
      obtain ⟨t,ht,hu⟩ := residue_bound (N:=n) hq a
      have he := error hn hq' (sixth hq hc)
      have hbig : 2*N < (roots q a).card^2*t^2 := by
        by_contra! h
        have := loss he h
        have := Nat.pow_le_pow_left hu 2
        omega
      obtain ⟨hmax,hexc⟩ := gap hq hc
      have hlong : N+2 < 2*n := by
        have hh := Nat.mul_le_mul_right (t^2) hmax
        rw [mul_assoc, mul_assoc 8] at hh
        omega
      have hr : 0 < (roots q a).card := Nat.pos_of_ne_zero (by
        intro h
        rw [h] at hu
        simp at hu
        omega)
      refine ⟨hlong, ?_⟩
      rcases hexc with h|rfl|rfl
      · have hh := Nat.mul_le_mul_right (t^2) h
        rw [mul_assoc 2] at hh
        omega
      · obtain ⟨r,rfl⟩ := at24 hc hr
        exact False.elim ((away.resolve_left hlong.not_ge) ⟨1,r,by decide,rfl,by norm_num⟩)
      · obtain ⟨c,r,hc',ha⟩ := at120 hc hr
        exact ⟨1,c,r,by decide,hc',rfl,by simpa⟩
    · rcases descent hq hc (by omega : 0 < Q n q a) with
        ⟨p,b,d,hp,hb,hlt,rfl,rfl⟩ | ⟨b,d,hb,hlt,hu⟩
      · rw [Nat.cast_mul, Nat.cast_pow, scale n _ _ (by omega : (p:ℤ) ≠ 0)] at high
        have ha : 2*n ≤ N+2 ∨ ¬ Family b d := by
          apply away.imp_right
          rintro hf ⟨z,r,hz,e,f⟩
          exact hf ⟨p*z,r,Nat.mul_pos hp hz,by rw [e];ring,by rw [f,Nat.cast_mul];ring⟩
        obtain ⟨h, z,c,r,hz,hc',e,f⟩ := ih b hlt n d hb hn' ha high
        exact ⟨h,p*z,c,r,Nat.mul_pos hp hz,hc',by rw [e];ring,by rw [f,Nat.cast_mul];ring⟩
      · have hs := high.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2))
        have := (ih b hlt (n/2+1) d hb (by omega) (.inl (by omega)) hs).1
        omega

private theorem not_five (z : ℕ) (hz : 0 < z) (y : ℕ) (he : y^2 = 5*z^2) : False := by
  induction z using Nat.strong_induction_on generalizing y with
  | h z ih =>
    have hd : 5 ∣ y^2 := by rw [he]; exact Nat.dvd_mul_right _ _
    obtain ⟨x,rfl⟩ := Nat.prime_five.dvd_of_dvd_pow hd
    have eq : z^2 = 5*x^2 := by nlinarith
    exact ih x (by nlinarith) (by nlinarith) z eq

/-- No positive square multiple of step 120 is a square multiple of step 24. -/
theorem outside {z : ℕ} (hz : 0 < z) (a : ℤ) : ¬ Family (z^2*120) a := by
  rintro ⟨y,_,_,e,_⟩
  exact not_five z hz y (by nlinarith)

theorem outside120 (a : ℤ) : ¬ Family 120 a := outside (z:=1) (by decide) a

noncomputable def value (N : ℕ) := max (Q N 120 1) (Q N 120 49)

/-- The starting class must win at length N. Its allowed shifts depend on
that class's own adjacent square positions. -/
def Winner (N q : ℕ) (a : ℤ) : Prop :=
  ∃ (z : ℕ) (c r : ℤ) (k : ℕ), 0 < z ∧ Base c ∧ q = z^2*120 ∧
    a = (z:ℤ)^2*(c+120*r) ∧ Q N 120 c = value N ∧
    H c k < N ∧ (N:ℤ) ≤ H c (k+1) ∧ Tie c N k r

theorem winner_outside {N q : ℕ} {a : ℤ} (hw : Winner N q a) :
    0 < q ∧ ¬ Family q a := by
  obtain ⟨z,_,_,_,hz,_,rfl,_⟩ := hw
  exact ⟨by positivity, outside hz a⟩

theorem value_attained (N : ℕ) : ∃ c, Base c ∧ Q N 120 c = value N := by
  unfold value
  rcases le_total (Q N 120 1) (Q N 120 49) with h|h
  · exact ⟨49,Or.inr rfl,(max_eq_right h).symm⟩
  · exact ⟨1,Or.inl rfl,(max_eq_left h).symm⟩

private theorem scaled {z : ℕ} (hz : 0 < z) (N : ℕ) (c r : ℤ) :
    Q N (↑(z^2*120 : ℕ)) ((z:ℤ)^2*(c+120*r)) = Q N 120 (c+120*r) := by
  push_cast
  exact scale N 120 _ (by omega : (z:ℤ) ≠ 0)

theorem exact_of_height {N L : ℕ} (hn : 2^72 ≤ N) (hl : L^2 ≤ N) (height : Height 2 1 L)
    (q : ℕ) (a : ℤ) (hq : 0 < q) (hF : ¬ Family q a) :
    Q N q a ≤ value N ∧ (Q N q a = value N ↔ Winner N q a) := by
  have top (h : value N ≤ Q N q a) : Q N q a = value N ∧ Winner N q a := by
    obtain ⟨b,hb,eb⟩ := value_attained N
    have high := (benchmark hb hn).trans_le
      (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (eb.le.trans h) 2))
    obtain ⟨_,z,c,r,hz,hc,rfl,rfl⟩ := detect hn hl height q N a hq le_rfl (.inr hF) high
    obtain ⟨k,lo,hi,eq⟩ := bracket hc (by omega : 0 < N)
    obtain ⟨hu,ht,_⟩ := windows hc (large_index hc hn hi) lo hi r
    rw [scaled hz] at h ⊢
    have hbase : Q N 120 c ≤ value N := by
      unfold value
      rcases hc with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact ⟨by omega,z,c,r,k,hz,hc,rfl,rfl,by omega,lo,hi,ht.mp (by omega)⟩
  refine ⟨le_of_not_gt (fun h => h.ne (top h.le).1.symm),
    fun h => (top h.ge).2,?_⟩
  rintro ⟨z,c,r,k,hz,hc,rfl,rfl,hv,lo,hi,ht⟩
  obtain ⟨_,tie,eq⟩ := windows hc (large_index hc hn hi) lo hi r
  rw [scaled hz,tie.mpr ht,← eq,hv]

/-- Both strict comparisons have arbitrarily large witnesses. -/
theorem alternate (B : ℕ) :
    (∃ N > B, Q N 120 49 < Q N 120 1) ∧ (∃ N > B, Q N 120 1 < Q N 120 49) := by
  let s := B+1
  have c1 : Base 1 := Or.inl rfl
  have c49 : Base 49 := Or.inr rfl
  have ⟨h1,h2⟩ := jumps s
  have hs : B < s := by omega
  constructor
  · let N := (H 1 (4*s)).toNat + 1
    have hl := index_bound c1 (4*s)
    have h : 4*s+1 ≤ Q N 120 1 := (at_zero c1).mpr (by unfold N; omega)
    have u : ¬4*s+1 ≤ Q N 120 49 := (at_zero c49).not.mpr (by unfold N; omega)
    exact ⟨N, by unfold N; omega, by omega⟩
  · let N := (H 49 (4*s+2)).toNat + 1
    have hl := index_bound c49 (4*s+2)
    have h : 4*s+2+1 ≤ Q N 120 49 := (at_zero c49).mpr (by unfold N; omega)
    have u : ¬4*s+2+1 ≤ Q N 120 1 := (at_zero c1).not.mpr (by unfold N; omega)
    exact ⟨N, by unfold N; omega, by omega⟩

end Squares.Second
