import SquarefreeBlocks
import Mathlib.Tactic.FieldSimp

/-!
# The matching-moments lower bound

We take an elementary progression of pairwise coprime blocks. They may
be composite. The shift is sieved to make the product squarefree. No hypothesis on primes in progressions enters the proof.
-/
noncomputable section
namespace Moments
open Finset
variable {n d r A R : ℕ} {ε : ℝ}

lemma size (hA : 0 < A) (hR : n * R ≤ A) (hn : 0 < n) :
    A ≤ modulus n A R ∧ modulus n A R ≤ (2 * A) ^ n := by
  have h₁ : ∀ i : Fin n, A ≤ moduli n A R i := fun _ => Nat.le_add_right _ _
  constructor
  · have hi : 0 < modulus n A R := prod_pos fun i _ => hA.trans_le (h₁ i)
    let i : Fin n := ⟨0, hn⟩
    exact (h₁ i).trans (Nat.le_of_dvd hi (dvd_prod_of_mem _ (mem_univ _)))
  · have h : ∀ i : Fin n, moduli n A R i ≤ 2 * A := by
      intro i
      have h' := (Nat.mul_le_mul_right R i.isLt.le).trans hR
      unfold moduli
      omega
    simpa [modulus] using prod_le_pow_card univ (moduli n A R) (2*A) fun i _ => h i

/-- The strict exponent gap absorbs every constant depending on n,d,r,R. -/
lemma choose_start (n d r : ℕ) (hR : 0 < R) (hn : 0 < n)
    (hdiv : ∀ k, 0 < k → k ≤ 4*n → k ∣ R)
    (he : 0 < ε) (hex : n * ε < (r : ℝ) + 1) (B : ℕ) :
    ∃ t A : ℕ, A = 1 + t * R ∧ d ≤ A ∧ 0 < A ∧ B < modulus n A R ∧
      Squarefree (modulus n A R) ∧
      (scale n d r R : ℝ) * (modulus n A R : ℝ) ^ ε < (A : ℝ) ^ (r+1) := by
  let C : ℝ := scale n d r R * (2 : ℝ) ^ ((n : ℝ) * ε)
  let δ : ℝ := (r : ℝ) + 1 - n * ε
  have hδ : 0 < δ := sub_pos.mpr hex
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨u, hu⟩ := exists_nat_gt (C ^ δ⁻¹)
  obtain ⟨t, ht0, hsq⟩ := squarefree_shift hn hR hdiv (u + d + n * R + B)
  let A := 1 + t * R
  have ht : t ≤ t * R := Nat.le_mul_of_pos_right t hR
  have ha : u < A ∧ d ≤ A ∧ n * R ≤ A ∧ B < A := by unfold A; omega
  have hA : 0 < A := by omega
  obtain ⟨hlo, hhi⟩ := size hA ha.2.2.1 hn
  refine ⟨t, A, rfl, ha.2.1, hA, ha.2.2.2.trans_le hlo, hsq, ?_⟩
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hc : C < (A : ℝ) ^ δ := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hC δ⁻¹)
      (hu.trans (Nat.cast_lt.mpr ha.1)) hδ
    rwa [Real.rpow_inv_rpow hC hδ.ne'] at h
  have hhi' : (modulus n A R : ℝ) ≤ (2 * (A : ℝ)) ^ n := by exact_mod_cast hhi
  have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hhi' he.le
  rw [← Real.rpow_natCast_mul (by positivity), Real.mul_rpow (by norm_num) hAr.le] at h
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) ?_
  rw [← mul_assoc]
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hc (Real.rpow_pos_of_pos hAr _)) ?_
  rw [← Real.rpow_add hAr, show δ + n * ε = ↑(r+1 : ℕ) by unfold δ; push_cast; ring,
    Real.rpow_natCast]

lemma short {a b : Word n d} (h : ∀ j < r, moment a j = moment b j)
    (hA : 0 < A) (hm : 0 < modulus n A R)
    (hc : (scale n d r R : ℝ) * (modulus n A R : ℝ) ^ ε < (A : ℝ) ^ (r+1))
    (hle : value A R b 0 ≤ value A R a 0) :
    ((value A R a 0 - value A R b 0 : ℕ) : ℝ) < (modulus n A R : ℝ) ^ (1-ε) := by
  have hm' : (0 : ℝ) < modulus n A R := by exact_mod_cast hm
  have h' : ((value A R a 0 - value A R b 0 : ℕ) : ℝ) = gap A R a b 0 := by
    rw [Nat.cast_sub hle, gap, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  rw [h', Real.rpow_sub hm', Real.rpow_one, lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ (A : ℝ) ^ (r+1) by positivity)
  rw [← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (diameter A R a b h) (by positivity)) ?_
  exact (mul_right_comm _ _ _).trans_lt (mul_lt_mul_of_pos_right hc hm')

/-- One common family of witnesses for both counting problems. -/
theorem witnesses (hn : 0 < n) (hd : 0 < d) (he : 0 < ε)
    (hex : n * ε < (r : ℝ) + 1) (B : ℕ) :
    ∃ (A R z : ℕ) (T : Finset (Word n d)),
      B < modulus n A R ∧ Squarefree (modulus n A R) ∧ d ≤ A ∧
      (∀ i, (moduli n A R i).Coprime (cofactor A R i)) ∧
      (∀ p : ℕ, p.Prime → p ∣ modulus n A R → d < p) ∧
      (∀ a ∈ T, z ≤ value A R a 0) ∧
      (∀ a ∈ T, ((value A R a 0 - z : ℕ) : ℝ) < (modulus n A R : ℝ) ^ (1-ε)) ∧
      d ^ n ≤ boxes n d r * (T.image fun a => value A R a 0 - z).card := by
  let R := (4*n+d).factorial
  obtain ⟨t, A, hA, hdA, hpos, hm, hsq, hs⟩ :=
    choose_start n d r (Nat.factorial_pos (4*n+d)) hn
      (fun _ hk hkn => Nat.dvd_factorial hk (by omega)) he hex B
  have hc := block_coprime (n := n) hA fun k hk hkn =>
    Nat.dvd_factorial hk (by omega)
  obtain ⟨T, hlarge, hmatch⟩ := matching n d r
  have hT : T.Nonempty := by
    by_contra! h
    rw [h, card_empty, mul_zero] at hlarge
    exact (Nat.not_le_of_lt (pow_pos hd n)) hlarge
  obtain ⟨b, hb, hmin⟩ := exists_min_image T (fun a => value A R a 0) hT
  refine ⟨A, R, value A R b 0, T, hm, hsq, hdA, hc, ?_, hmin, ?_, ?_⟩
  · intro p hp hpm
    obtain ⟨i, hi⟩ := prime_block hp hpm
    by_contra! h
    exact large_prime hp hA hi (Nat.dvd_factorial hp.pos (by omega))
  · intro a ha
    exact short (hmatch a ha b hb) hpos (Nat.zero_le B |>.trans_lt hm) hs (hmin a ha)
  · have hinj : Set.InjOn (fun a : Word n d => value A R a 0 - value A R b 0) (T : Set (Word n d)) := by
      intro x hx y hy hxy
      apply injective hc hdA
      have hx' : value A R b 0 ≤ value A R x 0 := hmin _ hx
      have hy' : value A R b 0 ≤ value A R y 0 := hmin _ hy
      exact (Nat.sub_add_cancel hx').symm.trans
        ((congrArg (· + value A R b 0) hxy).trans (Nat.sub_add_cancel hy'))
    rwa [card_image_of_injOn hinj]

/-- Exact moment lower bound for Conjecture 10, at arbitrarily large moduli. -/
theorem lower_bound_10 (hn : 0 < n) (hd : 0 < d) (he : 0 < ε)
    (hex : n * ε < (r : ℝ) + 1) (B : ℕ) :
    ∃ (m : ℕ) (S : Finset ℕ), B < m ∧ Squarefree m ∧
      (∀ x ∈ S, (x : ℝ) < (m : ℝ) ^ (1-ε)) ∧
      (∀ p : ℕ, p.Prime → p ∣ m →
        (S.image fun x => x % (p ^ m.factorization p)).card ≤ d) ∧
      d ^ n ≤ boxes n d r * S.card := by
  obtain ⟨A, R, z, T, hm, hsq, _, hc, _, hz, hs, hb⟩ := witnesses hn hd he hex B
  refine ⟨_, _, hm, hsq, ?_, fun _ => few hc T z hz, hb⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact hs a ha

#print axioms lower_bound_10
end Moments
