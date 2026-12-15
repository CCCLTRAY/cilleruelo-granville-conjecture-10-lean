import Squares.Center
import Squares.Forward

/-! Reverse transference: a two-list example forces many squares in a
progression whose two primitive coefficients simultaneously exceed the
specified heights. -/
namespace Squares
open Finset

private lemma dyadic {D : ℕ} {ε : ℝ} (hd : 0 < D) (he : 0 < ε) :
    ∃ k : ℕ, (D:ℝ)^ε < ((2^(k+1):ℕ):ℝ) ∧ ((2^(k+1):ℕ):ℝ) ≤ 2*(D:ℝ)^ε := by
  obtain ⟨k,hk,hl⟩ := exists_nat_pow_near
    (Real.one_le_rpow (show 1 ≤ (D:ℝ) by exact_mod_cast hd) he.le) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,by push_cast; exact hl,?_⟩
  push_cast
  rw [pow_succ']
  gcongr

private lemma short_length {D r m w : ℕ} {ε : ℝ} (hd : 1 < D)
    (he : ε < 1) (hr : r < 3*D) (hm : (m:ℝ) ≤ 2*(D:ℝ)^ε)
    (hw : 8*(w:ℝ) < (D:ℝ)^(1-ε)) :
    ((w*(2*r+m*w)/D+1:ℕ):ℝ) < (D:ℝ)^(1-ε) := by
  have hd' : 0 < (D:ℝ) := by positivity
  by_cases h : w = 0
  · simp only [h,zero_mul,Nat.zero_div,zero_add,Nat.cast_one]
    exact Real.one_lt_rpow (by exact_mod_cast hd) (by linarith)
  let Y := (D:ℝ)^(1-ε)
  have hy : 8 < Y := lt_of_le_of_lt
    (show (8:ℝ) ≤ 8*w by
      have : (1:ℝ) ≤ w := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      linarith) hw
  have hm' : (m:ℝ)*Y ≤ 2*D := by
    calc
      _ ≤ 2*(D:ℝ)^ε*Y := mul_le_mul_of_nonneg_right hm (by unfold Y; positivity)
      _ = 2*D := by
        unfold Y
        rw [mul_assoc, ← Real.rpow_add hd',add_sub_cancel,Real.rpow_one]
  have hmw : (m:ℝ)*w ≤ D/4 := by
    have hw' : 8*(w:ℝ) < Y := hw
    nlinarith [mul_le_mul_of_nonneg_left hw'.le (Nat.cast_nonneg (α:=ℝ) m)]
  have hr' : (r:ℝ) < 3*D := by exact_mod_cast hr
  let n := w*(2*r+m*w)/D
  have hh : (n:ℝ)*D ≤ (w:ℝ)*(2*r+m*w) := by
    exact_mod_cast Nat.div_mul_le_self (w*(2*r+m*w)) D
  have hn : (n:ℝ) ≤ 25/4*w := by
    apply le_of_mul_le_mul_right _ hd'
    nlinarith [mul_le_mul_of_nonneg_left
      (show 2*(r:ℝ)+m*w ≤ 25/4*D by linarith) (Nat.cast_nonneg (α:=ℝ) w)]
  rw [Nat.cast_add,Nat.cast_one]
  change (n:ℝ)+1 < Y
  change 8*(w:ℝ) < Y at hw
  linarith

private lemma large {D m N r : ℕ} {δ ε : ℝ} (hd : 0 < δ) (hD : 1 < D)
    (he : ε = δ/(2+δ)) (hm : (D:ℝ)^ε < m) (hr : D ≤ r)
    (hn : (N:ℝ) < (D:ℝ)^(1-ε)) : BothLarge δ N (m*D) (↑(r^2:ℕ)) := by
  have hpos : 0 < (D:ℝ) := by positivity
  constructor
  · have ht := Real.rpow_lt_rpow (Nat.cast_nonneg N) hn (by positivity : 0 < 1+δ)
    rw [← Real.rpow_mul hpos.le,show (1-ε)*(1+δ) = ε+1 by rw [he]; field_simp; ring,
      Real.rpow_add hpos, Real.rpow_one] at ht
    rw [Nat.cast_mul]
    exact ht.trans (mul_lt_mul_of_pos_right hm hpos)
  · have ht := Real.rpow_lt_rpow (Nat.cast_nonneg N) hn (by positivity : 0 < 2+δ)
    rw [← Real.rpow_mul hpos.le,show (1-ε)*(2+δ) = ↑(2:ℕ) by
      rw [he]; push_cast; field_simp; ring,Real.rpow_natCast] at ht
    push_cast
    exact ht.trans_le (pow_le_pow_left₀ hpos.le (by exact_mod_cast hr) _)

private lemma count {D m s r w : ℕ} {U : Finset ℕ} (hm : 0 < m)
    (hs : ∀ t ∈ U, s ≤ t) (hw : ∀ t ∈ U, t-s ≤ w)
    (hv : ∀ t ∈ U, D ∣ (t-s)*(2*r+m*(t-s))) :
    U.card ≤ Q (w*(2*r+m*w)/D+1) (m*D:ℕ) (r^2:ℕ) := by
  let i (t : ℕ) := (t-s)*(2*r+m*(t-s))/D
  have hi (t) (ht : t ∈ U) : r^2+(m*D)*i t = (r+m*(t-s))^2 := by
    rw [mul_assoc,show D*i t = _ from Nat.mul_div_cancel' (hv _ ht)]
    ring
  apply card_le_card_of_injOn i
  · intro t ht
    apply mem_hits.mpr
    constructor
    · apply Nat.lt_succ_of_le
      apply Nat.div_le_div_right
      have := hw t ht
      gcongr
    · exact ⟨↑(r+m*(t-s):ℕ),by exact_mod_cast hi _ ht⟩
  · intro t ht u hu h
    have h1 := hi t ht
    rw [h,hi _ hu] at h1
    have he : r+m*(u-s) = r+m*(t-s) := Nat.pow_left_injective (by decide : 2 ≠ 0) h1
    have ee := Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)
    have := hs t ht
    have := hs u hu
    omega

/-- This compares witnesses directly. In particular it does not rely on
the finiteness of the optimal constants or any linear forms theorem. -/
theorem reverse_transfer {δ : ℝ} (hd : 0 < δ) {M : ℕ} (hm : M ≠ 0) {S : Finset ℕ}
    (hb : Short (δ/(2+δ)) M S) (ht : Two M S) :
    ∃ (N q : ℕ) (a : ℤ), 0 < N ∧ 0 < q ∧ q.Coprime a.natAbs ∧
      BothLarge δ N q a ∧ S.card ≤ 16 * Q N q a := by
  by_cases h : S.card ≤ 16
  · have e : Q 1 (↑(2:ℕ)) 9 ≥ 1 := card_pos.mpr ⟨0, mem_hits.mpr ⟨by decide,3,by norm_num⟩⟩
    refine ⟨1,2,9,one_pos,by decide,by decide,?_,by omega⟩
    norm_num [BothLarge]
  let ε := δ/(2+δ)
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have htwo : (S.image fun x => x % 2 ^ M.factorization 2).card ≤ 2*1 := by
    by_cases h2 : 2 ∣ M
    · exact ht 2 Nat.prime_two h2
    · simp only [Nat.factorization_eq_zero_of_not_dvd h2,pow_zero,Nat.mod_one]
      refine le_trans (card_le_one.mpr ?_) (by decide : 1 ≤ 2*1)
      intro x hx y hy
      simp only [mem_image] at hx hy
      obtain ⟨_,_,rfl⟩ := hx
      obtain ⟨_,_,rfl⟩ := hy
      rfl
  obtain ⟨V,hV,hc,hv⟩ := half htwo
  obtain ⟨D,T,hD,hT,hz,hb',ht',hu,ho⟩ :=
    normalize hm he (card_pos.mp (by omega : 0 < V.card)) (fun x hx => hb x (hV hx))
      (show Two M V from fun p hp hpm =>
        (card_le_card (image_mono _ hV)).trans (ht p hp hpm))
  have hodd := ho hv
  have hd' : 1 < D := by
    by_contra! h1
    have heq : D = 1 := by omega
    have hh : T ⊆ {0} := by
      intro t ht
      have ht' := hb' t ht
      rw [heq,Nat.cast_one,Real.one_rpow] at ht'
      have hlt : t < 1 := by exact_mod_cast ht'
      exact mem_singleton.mpr (by omega)
    have := card_le_card hh
    rw [card_singleton] at this
    omega
  obtain ⟨B,hB,hbB⟩ := split_data hD hz ht' hu
  obtain ⟨c,hc',hct⟩ := center hB hodd hbB
  obtain ⟨U,hU,hcard,hthin⟩ := thin_eight (show T.Nonempty from ⟨0,hz⟩) hb'
  have hn : U.Nonempty := card_pos.mp (by omega)
  let s := U.min' hn
  let w := U.max' hn - s
  have hs (t) (ht : t ∈ U) : s ≤ t := min'_le _ _ ht
  obtain ⟨k,hk,hk'⟩ := dyadic (Nat.pos_of_ne_zero hD) he
  let m := 2^(k+1)
  obtain ⟨r,hr,hr',hcop,hdiv⟩ := dilate (Nat.pos_of_ne_zero hD) hodd hc' hct
    (hU (min'_mem U hn)) k
  have hw : 8*(w:ℝ) < (D:ℝ)^(1-ε) := by
    rw [show w = U.max' hn - s from rfl,Nat.cast_sub (hs _ (max'_mem U hn))]
    exact hthin _ (max'_mem U hn) _ (min'_mem U hn)
  let N := w*(2*r+m*w)/D+1
  refine ⟨N,m*D,(↑(r^2:ℕ)),Nat.succ_pos _,by unfold m; positivity,
    by simpa using hcop,large hd hd' rfl hk hr (short_length hd' he1 hr' hk' hw),?_⟩
  have hbound : U.card ≤ Q N (m*D:ℕ) (r^2:ℕ) :=
    count (by unfold m; positivity) hs
      (fun t ht => Nat.sub_le_sub_right (le_max' _ _ ht) _)
      (fun t ht => hdiv t (hU ht) (hs t ht))
  omega
end Squares
