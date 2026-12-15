import Squares.Reverse
import Optimal

/-! Optimal constants, with all quantifiers over intervals, prime powers,
polynomials and primitive progressions made explicit. -/
noncomputable section
namespace Squares
open Finset Moments

/-- The optimal number of hits for coefficients exceeding the indicated bounds.
The flag selects the intersection (true) or the union (false). -/
def counts (both : Bool) (δ : ℝ) : Set ℕ :=
  {k | ∃ (N q : ℕ) (a : ℤ), 0 < N ∧ 0 < q ∧ q.Coprime a.natAbs ∧
    (if both then BothLarge δ N q a else EitherLarge δ N q a) ∧ k = Q N q a}

def K (both : Bool) (δ : ℝ) := sSup (counts both δ)

lemma incl {δ : ℝ} : counts true δ ⊆ counts false δ := by
  rintro k ⟨N,q,a,hn,hq,hc,hh,rfl⟩
  change BothLarge δ N q a at hh
  exact ⟨N,q,a,hn,hq,hc,show EitherLarge δ N q a from .inl hh.1,rfl⟩

lemma upper_aux {δ : ℝ} (hd : 0 < δ) {k : ℕ} (hk : k ∈ counts false δ) :
    k ≤ 2 * N10 2 (δ/(2+2*δ)) := by
  obtain ⟨N,q,a,_,hq,hc,h,rfl⟩ := hk
  obtain ⟨S,hb,ht,hS⟩ := forward hd hq hc (show EitherLarge δ N q a from h)
  exact hS.trans (Nat.mul_le_mul_left _ (le_csSup (bounded10 2 (by positivity : 0 < δ/(2+2*δ)))
    ⟨q,S,hq.ne',hb,ht,rfl⟩))

lemma bounded (both : Bool) {δ : ℝ} (hd : 0 < δ) : BddAbove (counts both δ) := by
  refine ⟨2 * N10 2 (δ/(2+2*δ)), ?_⟩
  intro k hk
  cases both
  · exact upper_aux hd hk
  · exact upper_aux hd (incl hk)

theorem comparison {δ : ℝ} (hd : 0 < δ) :
    N10 2 (δ/(2+δ)) ≤ 16 * K true δ ∧ K true δ ≤ K false δ ∧
      K false δ ≤ 2 * N10 2 (δ/(2+2*δ)) := by
  refine ⟨csSup_le' ?_,csSup_le' (fun _ hk => le_csSup (bounded false hd) (incl hk)),
    csSup_le' (fun _ hk => upper_aux hd hk)⟩
  rintro k ⟨M,S,hM,hb,ht,rfl⟩
  obtain ⟨N,q,a,hn,hq,hc,hh,hu⟩ := reverse_transfer hd hM hb ht
  exact hu.trans (Nat.mul_le_mul_left _ (le_csSup (bounded true hd) ⟨N,q,a,hn,hq,hc,hh,rfl⟩))

/-- A version of the equivalence proving finiteness from finiteness in either
direction, directly from the finite comparisons. -/
theorem finiteness_iff :
    (∀ ε : ℝ, 0 < ε → BddAbove (counts10 2 ε)) ↔
    (∀ δ : ℝ, 0 < δ → BddAbove (counts true δ)) := by
  constructor
  · intro h δ hd
    obtain ⟨L,hL⟩ := h (δ/(2+2*δ)) (by positivity)
    refine ⟨2*L,?_⟩
    intro k hk
    obtain ⟨N,q,a,_,hq,hc,he,rfl⟩ := incl hk
    obtain ⟨S,hb,ht,hS⟩ := forward hd hq hc (show EitherLarge δ N q a from he)
    exact hS.trans (Nat.mul_le_mul_left _ (hL ⟨q,S,hq.ne',hb,ht,rfl⟩))
  · intro h ε he
    by_cases h1 : ε < 1
    · let δ := 2*ε/(1-ε)
      have hd : 0 < δ := div_pos (by positivity) (by linarith)
      have hδ : δ/(2+δ) = ε := by
        rw [div_eq_iff (by positivity : (2:ℝ)+δ ≠ 0)]
        unfold δ
        have hh : 1-ε ≠ 0 := by linarith
        field_simp
        ring
      obtain ⟨L,hL⟩ := h δ hd
      refine ⟨16*L,?_⟩
      rintro k ⟨M,S,hM,hb,ht,rfl⟩
      have hs : Short (δ/(2+δ)) M S := hδ.symm ▸ (show Short ε M S from hb)
      obtain ⟨N,q,a,hn,hq,hc,hh,hu⟩ := reverse_transfer hd hM hs ht
      exact hu.trans (Nat.mul_le_mul_left _ (hL ⟨N,q,a,hn,hq,hc,hh,rfl⟩))
    refine ⟨1,?_⟩
    rintro k ⟨M,S,hM,hb,_,rfl⟩
    refine (card_le_card (show S ⊆ {0} from ?_)).trans (by simp)
    intro x hx
    have hl := (hb x hx).trans_le (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM) (by linarith))
    have : x < 1 := by exact_mod_cast hl
    exact mem_singleton.mpr (by omega)

open Polynomial in
theorem quadratic_constants {ε : ℝ} (he : 0 < ε) :
    N11 2 ε = N10 2 ε := by
  apply le_antisymm
  · apply csSup_le'
    rintro k ⟨M,f,hm,hf,hd,hg,rfl⟩
    apply le_csSup (bounded10 2 he)
    refine ⟨M,_,hm,?_,?_,rfl⟩
    · exact fun x hx => Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hx).1)
    · intro p hp hdv
      exact (CG11.few_roots hm hp hdv hf (by omega) (hg p hp)
        (fun x hx => (mem_filter.mp hx).2)).trans hd.le
  apply csSup_le'
  rintro k ⟨M,S,hm,hb,ht,rfl⟩
  by_cases h : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨D,T,hd,hcard,h0,hb',ht',hu,-⟩ := normalize hm he h hb ht
  obtain ⟨B,hB,hs⟩ := split_data hd h0 ht' hu
  let f : ℤ[X] := X*(X-C (B:ℤ))
  have hf : f.Monic := monic_X.mul (monic_X_sub_C _)
  have hdeg : f.natDegree = 2 := by
    rw [show f = X*(X-C (B:ℤ)) from rfl,natDegree_mul (by simp) (monic_X_sub_C _).ne_zero,
      natDegree_X,natDegree_X_sub_C]
  have hg : f.discr = (B:ℤ)^2 := by
    have e : f.degree = 2 := by rw [degree_eq_natDegree hf.ne_zero,hdeg]; rfl
    rw [discr_of_degree_eq_two e]
    simp [f,mul_sub]
  have hu' (p : ℕ) (hp : p.Prime) (hpd : p^2 ∣ D) : ¬(p:ℤ) ∣ f.discr := by
    rw [hg, ← Nat.cast_pow,Int.natCast_dvd_natCast]
    exact fun hp' => hp.ne_one ((hB.pow_right 2).coprime_dvd_left
      ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hpd) |>.eq_one_of_dvd hp')
  rw [← hcard]
  refine le_trans (card_le_card ?_) (le_csSup (bounded11 (by decide : 2 ≤ 2) he)
    ⟨D,f,hd,hf,hdeg,hu',rfl⟩)
  intro t ht
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hb' t ht)),?_⟩
  have hh := (hs t ht).symm.dvd
  simp only [Nat.cast_pow,Nat.cast_mul] at hh
  simp only [f,eval_mul,eval_X,eval_sub,eval_C]
  convert hh using 1
  ring

#print axioms comparison
#print axioms quadratic_constants
#print axioms finiteness_iff
end Squares
