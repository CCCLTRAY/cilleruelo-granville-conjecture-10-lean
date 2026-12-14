import RamifiedLocal
import CG10Full

/-!
# Polynomial congruences with arbitrary ramification

At p^e exactly dividing m we keep the ceiling of the larger of e/d and
e − vₚ(discr f)/2. The equivalent strict test below avoids infinite
valuations, real division and rounding. The discriminant may vanish.
-/
noncomputable section
namespace Ramified
open Polynomial Finset

variable {d e p k m : ℕ} {D : ℤ}

def levels (d e p : ℕ) (D : ℤ) : Finset ℕ := by
  classical
  exact (range e).filter fun k => admissible d e p k D

lemma level_mem : k ∈ levels d e p D ↔ admissible d e p k D := by
  classical
  rw [levels, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

def depth (d e p : ℕ) (D : ℤ) :=
  if h : (levels d e p D).Nonempty then (levels d e p D).max' h + 1 else 0

/-- Characterizes the exponent exactly, including the zero discriminant case. -/
theorem lt_depth : k < depth d e p D ↔
    k < e ∧ (k*d < e ∨ ¬ (p : ℤ) ^ (2*(e-k)) ∣ D) := by
  change _ ↔ admissible d e p k D
  unfold depth
  split
  · rename_i h
    constructor
    · intro hk
      let j := (levels d e p D).max' h
      have hj : admissible d e p j D := level_mem.mp (max'_mem _ _)
      have hkj : k ≤ j := Nat.le_of_lt_succ hk
      refine ⟨hkj.trans_lt hj.1, ?_⟩
      rcases hj.2 with h₁ | h₂
      · exact Or.inl ((Nat.mul_le_mul_right d hkj).trans_lt h₁)
      · exact Or.inr fun hdiv => h₂ ((pow_dvd_pow _ (by omega : 2*(e-j) ≤ 2*(e-k))).trans hdiv)
    · exact fun hk => Nat.lt_succ_of_le (le_max' _ _ (level_mem.mpr hk))
  · rename_i h
    exact ⟨by omega, fun hk => (h ⟨k, level_mem.mpr hk⟩).elim⟩

def reduced (f : ℤ[X]) (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ depth f.natDegree (m.factorization p) p f.discr

lemma reduced_ne (f : ℤ[X]) (m : ℕ) : reduced f m ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero

lemma exponent (f : ℤ[X]) (hp : p.Prime) (hpm : p ∣ reduced f m) :
    (reduced f m).factorization p = depth f.natDegree (m.factorization p) p f.discr := by
  obtain ⟨q, hq, h⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpm
  have hq' := (Nat.mem_primeFactors.mp hq).1
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq').mp (hp.dvd_of_dvd_pow h)
  subst q
  rw [reduced, Nat.factorization_prod_apply (fun _ h => pow_ne_zero _
    (Nat.mem_primeFactors.mp h).1.ne_zero), sum_eq_single_of_mem p hq]
  · exact Nat.factorization_pow_self hp
  · intro q hq hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdiv
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hq).1).mp
      (hp.dvd_of_dvd_pow hdiv)).symm

/-- Every prime power of the reduced modulus sees at most d occupied classes. -/
lemma few {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (a : ℤ) (S : Finset ℕ) (hS : ∀ x ∈ S, (m : ℤ) ∣ f.eval (a + (x : ℤ)))
    (hp : p.Prime) (hpm : p ∣ reduced f m) :
    (S.image fun x => x % (p ^ (reduced f m).factorization p)).card ≤ f.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  have hs := hp.factorization_pos_of_dvd (reduced_ne f m) hpm
  rw [exponent f hp hpm] at hs ⊢
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := lt_depth.mp (by rw [hk]; exact Nat.lt_succ_self k :
    k < depth f.natDegree (m.factorization p) p f.discr)
  rw [hk]
  apply roots hf hd h a S
  intro x hx
  rw [← Nat.cast_pow]
  exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans (hS _ hx)

/-- The ramified extension, on any translate of the half-open interval
of length B^(1−ε), for B the reduced modulus. -/
theorem polynomial_interval (d : ℕ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, m ≠ 0 → ∀ f : ℤ[X], f.Monic → f.natDegree = d → ∀ a : ℤ,
      ((Finset.Ico a (a + (⌈(reduced f m : ℝ) ^ (1-ε)⌉₊ : ℤ))).filter
        fun y => (m : ℤ) ∣ f.eval y).card ≤ N := by
  obtain ⟨N, hN⟩ := CG10.cilleruelo_granville_10 d ε he
  refine ⟨N, ?_⟩
  intro m _ f hf hdeg a
  let B := reduced f m
  let H := ⌈(B : ℝ) ^ (1-ε)⌉₊
  let S := (Finset.Ico a (a + H)).filter fun y => (m : ℤ) ∣ f.eval y
  let z (y : ℤ) := (y-a).toNat
  have hz (y : ℤ) (hy : y ∈ S) : a + (z y : ℤ) = y := by
    have h := (mem_Ico.mp (mem_filter.mp hy).1).1
    unfold z
    omega
  have hinj : Set.InjOn z ↑S := by
    intro y hy x hx h
    exact (hz y hy).symm.trans ((congrArg (fun t : ℕ => a + (t : ℤ)) h).trans (hz x hx))
  change S.card ≤ N
  rw [← card_image_of_injOn hinj]
  apply hN B (reduced_ne f m)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp (mem_filter.mp hy).1
    exact Nat.lt_ceil.mp (show z y < H by unfold z; omega)
  · intro p hp hpm
    refine le_trans (few hf (by omega) a _ ?_ hp hpm) hdeg.le
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hz y hy]
    exact (mem_filter.mp hy).2

#print axioms polynomial_interval
end Ramified
