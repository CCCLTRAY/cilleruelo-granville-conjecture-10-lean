import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# From roots modulo a prime to roots modulo the full prime power

The valuation-one case is kept separate throughout. The discriminant is
Mathlib's `Polynomial.discr` over the integers.
-/
namespace CG11
open Polynomial

/-- A root is simple at a prime away from the discriminant. -/
lemma simple {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {p x : ℤ} (hg : ¬ p ∣ f.discr) (hx : p ∣ f.eval x) :
    ¬ p ∣ f.derivative.eval x := by
  intro h
  have hs := f.sylvesterDeriv_updateRow hd
  rw [hf.leadingCoeff, one_smul, Matrix.updateRow_eq_self] at hs
  obtain ⟨a, b, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f.derivative f
      (natDegree_derivative_le f) le_rfl (Or.inr hd.ne')
  have hh := congrArg (fun g : ℤ[X] => g.eval x) he
  simp only [eval_add, eval_mul, eval_C] at hh
  have hres : p ∣ f.derivative.resultant f (f.natDegree - 1) f.natDegree := by
    rw [← hh]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hx _)
  apply hg
  rw [discr, hs]
  exact dvd_mul_of_dvd_left hres _

/-- Two lifts of a simple root agree modulo the entire prime power. -/
lemma unique_lift {f : ℤ[X]} {p x y : ℤ} {e : ℕ} (hp : Prime p)
    (hs : ¬ p ∣ f.derivative.eval x) (hx : p ^ e ∣ f.eval x)
    (hy : p ^ e ∣ f.eval y) (hxy : p ∣ y - x) : p ^ e ∣ y - x := by
  obtain ⟨g, hg⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := x)
  have he := congrArg (fun h : ℤ[X] => h.derivative.eval x) hg
  simp [derivative_mul] at he
  have hn : ¬ p ∣ g.eval y := by
    intro hy'
    apply hs
    rw [he, ← sub_sub_cancel (g.eval y) (g.eval x)]
    exact dvd_sub hy' (hxy.trans (sub_dvd_eval_sub y x g))
  have hl := congrArg (fun h : ℤ[X] => h.eval y) hg
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hl
  have hd := dvd_sub hy hx
  rw [hl] at hd
  exact hp.pow_dvd_of_dvd_mul_right e hn hd

/-- Among any solutions, at most deg(f) classes occur modulo p^vₚ(m).
Only primes whose square divides m require a discriminant condition. -/
theorem few_roots {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hpm : p ∣ m)
    {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (hg : p ^ 2 ∣ m → ¬ (p : ℤ) ∣ f.discr)
    {S : Finset ℕ} (hS : ∀ x ∈ S, (m : ℤ) ∣ f.eval (x : ℤ)) :
    (S.image (fun x => x % (p ^ m.factorization p))).card ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  let F := f.map (Int.castRingHom (ZMod p))
  have hF : F ≠ 0 := (hf.map _).ne_zero
  let e := m.factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd hm hpm
  have hq : p ^ e ∣ m := Nat.ordProj_dvd _ _
  have hpq : p ∣ p ^ e := dvd_pow_self p he.ne'
  have hc (x : ℕ) : ((x % p ^ e : ℕ) : ZMod p) = (x : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd x hpq)
  have hroot (x : ℕ) (hx : x ∈ S) : (p : ℤ) ∣ f.eval (x : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hpm).trans (hS x hx)
  refine le_trans (b := F.roots.toFinset.card) ?_
    (F.roots.toFinset_card_le.trans ((card_roots' F).trans natDegree_map_le))
  apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod p))
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hF]
    change F.IsRoot ((x % p ^ e : ℕ) : ZMod p)
    rw [hc]
    have hv := eval_map_apply (p := f) (Int.castRingHom (ZMod p)) (x : ℤ)
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hv
    exact hv.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hroot x hx))
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    change ((x % p ^ e : ℕ) : ZMod p) = ((y % p ^ e : ℕ) : ZMod p) at hab
    rw [hc, hc] at hab
    have hxy := (ZMod.natCast_eq_natCast_iff _ _ _).mp hab
    change x ≡ y [MOD p ^ e]
    by_cases h : e = 1
    · rwa [h, pow_one]
    have h2 : p ^ 2 ∣ m := (pow_dvd_pow p (show 2 ≤ e by omega)).trans hq
    have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hr (z : ℕ) (hz : z ∈ S) : (p : ℤ) ^ e ∣ f.eval (z : ℤ) := by
      rw [← Nat.cast_pow]
      exact (Int.natCast_dvd_natCast.mpr hq).trans (hS z hz)
    rw [Nat.modEq_iff_dvd, Nat.cast_pow]
    exact unique_lift hp' (simple hf hd (hg h2) (hroot x hx)) (hr x hx) (hr y hy) hxy.dvd

end CG11
