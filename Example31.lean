import CG10

/- An exact witness for the parameters in Poonen's question.
   With m = 1141140 = 4 * 3 * 5 * 7 * 11 * 13 * 19, x^2 < m is x < √m. -/
namespace CG10

def sample : Finset ℕ := {0, 66, 143, 170, 208, 247, 275, 313, 341, 352, 390, 418,
    455, 560, 588, 598, 626, 637, 665, 703, 731, 770, 807, 808,
    835, 873, 912, 950, 978, 1017, 1055}

set_option maxHeartbeats 1200000 in
theorem witness31 :
    sample.card = 31 ∧ (∀ x ∈ sample, x^2 < 1141140) ∧
    (∀ p : ℕ, p.Prime → p ∣ 1141140 →
      (sample.image (fun n => n % (p ^ (1141140 : ℕ).factorization p))).card ≤ 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro p hp h
  rw [show 1141140 = 2 * (2 * (3 * (5 * (7 * (11 * (13 * 19)))))) by decide] at h
  simp only [hp.dvd_mul] at h
  have eqp (q : ℕ) (hq : q.Prime) (hd : p ∣ q) : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
  rcases h with h|h|h|h|h|h|h|h
  · rw [eqp 2 (by decide) h]; decide +kernel
  · rw [eqp 2 (by decide) h]; decide +kernel
  · rw [eqp 3 (by decide) h]; decide +kernel
  · rw [eqp 5 (by decide) h]; decide +kernel
  · rw [eqp 7 (by decide) h]; decide +kernel
  · rw [eqp 11 (by decide) h]; decide +kernel
  · rw [eqp 13 (by decide) h]; decide +kernel
  · rw [eqp 19 (by decide) h]; decide +kernel


/-- A lower bound on every universal constant for these parameters. -/
theorem lower_bound_31 (N : ℕ)
    (hN : ∀ m : ℕ, m ≠ 0 → ∀ Ω : ℕ → Finset ℕ,
      (∀ p : ℕ, p.Prime → p ∣ m → (Ω (p ^ m.factorization p)).card ≤ 4) →
      (solutions m (1/2) Ω).card ≤ N) : 31 ≤ N := by
  let Ω (q : ℕ) := sample.image (fun n => n % q)
  have h := hN 1141140 (by decide) Ω witness31.2.2
  rw [← witness31.1]
  refine (Finset.card_le_card ?_).trans h
  intro x hx
  classical
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · apply Finset.mem_range.mpr
    apply Nat.lt_ceil.mpr
    rw [show (1 : ℝ) - (1/2) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [Real.lt_sqrt (Nat.cast_nonneg x)]
    exact_mod_cast witness31.2.1 x hx
  · exact fun _ _ _ => Finset.mem_image.mpr ⟨x,hx,rfl⟩

#print axioms witness31
#print axioms lower_bound_31
end CG10
