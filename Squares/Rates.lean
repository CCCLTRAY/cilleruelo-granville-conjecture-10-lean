import Squares.Threshold

/-! The two changes of variable have the same first-order scale. We work
with real inequalities before taking either extended-real limit, so that
no finiteness of the normalized limsup is required. -/
noncomputable section
namespace Squares
open Filter Topology

private def weightFn (x : ℝ) := x^2 * Real.log (1/x)
private def sub (b t : ℝ) := t/(2+b*t)
private def factor (b t : ℝ) := 4/(2+b*t)^2 * (1-Real.log (2+b*t)*(Real.log t)⁻¹)

private lemma at0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma map_sub (b : ℝ) (hb : 0 < b) :
    Filter.map (sub b) (𝓝[>] 0) = 𝓝[>] 0 := by
  let v (x : ℝ) := 2*x/(1-b*x)
  have h : Tendsto (sub b) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [sub] using! at0.div (tendsto_const_nhds (x:=(2:ℝ)) |>.add
        (tendsto_const_nhds (x:=b) |>.mul at0)) (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      change 0 < t/(2+b*t)
      positivity
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 1-b*t := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) |>.sub
      (tendsto_const_nhds (x:=b) |>.mul at0)).eventually_const_lt (u:=0) (by norm_num)
  have hv : Tendsto v (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [v] using! (tendsto_const_nhds (x:=(2:ℝ)) |>.mul at0).div
        (tendsto_const_nhds (x:=(1:ℝ)) |>.sub
        (tendsto_const_nhds (x:=b) |>.mul at0)) (by norm_num)
    · filter_upwards [self_mem_nhdsWithin,hh] with t ht h'
      change 0 < t at ht
      exact div_pos (by positivity) h'
  have hi : sub b ∘ v =ᶠ[𝓝[>] 0] id := by
    filter_upwards [self_mem_nhdsWithin,hh] with t ht h'
    change 0 < t at ht
    change v t/(2+b*v t) = t
    have hp : 0 < v t := div_pos (by positivity) h'
    rw [div_eq_iff (by positivity : 2+b*v t ≠ 0)]
    have hz : v t * (1-b*t) = 2*t := div_mul_cancel₀ _ h'.ne'
    linarith
  apply le_antisymm h
  have hm := Filter.map_mono (m:=sub b) hv
  rwa [Filter.map_map, Filter.map_congr hi,Filter.map_id] at hm

private lemma factor_tends (b : ℝ) : Tendsto (factor b) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(2:ℝ)) |>.add (tendsto_const_nhds (x:=b) |>.mul at0))
  have h1 := (tendsto_const_nhds (x:=(4:ℝ))).div (h.pow 2) (by norm_num)
  have h2 := (h.log (by norm_num)).mul (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  have h3 := h1.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub h2)
  norm_num [Function.comp_def] at h3
  exact h3

private lemma scale_tends : Tendsto weightFn (𝓝[>] 0) (𝓝 0) := by
  unfold weightFn
  simpa [one_div,Real.log_inv,mul_comm] using!
    (tendsto_log_mul_rpow_nhdsGT_zero (show (0 : ℝ) < 2 by norm_num)).neg

private lemma factor_scale {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) :
    factor b t * weightFn t = 4 * weightFn (sub b t) := by
  have hl := (Real.log_neg ht ht').ne
  unfold weightFn factor sub
  rw [one_div,one_div, Real.log_inv,Real.log_inv,Real.log_div ht.ne' (by positivity)]
  have hd : (2+b*t) ≠ 0 := by positivity
  field_simp

private lemma limits {u v : ℝ → ℝ}
    (h : ∀ a b : ℝ, a < b → ∀ᶠ t : ℝ in 𝓝[>] 0, b < u t → a < v t) :
    (liminf (fun t => (u t : EReal)) (𝓝[>] 0) ≤ liminf (fun t => (v t : EReal)) (𝓝[>] 0)) ∧
    (limsup (fun t => (u t : EReal)) (𝓝[>] 0) ≤ limsup (fun t => (v t : EReal)) (𝓝[>] 0)) := by
  constructor
  · by_contra! he
    obtain ⟨a,ha,ha'⟩ := EReal.lt_iff_exists_real_btwn.mp he
    obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp ha'
    apply ha.not_ge
    apply le_liminf_of_le (h:=?_)
    filter_upwards [eventually_lt_of_lt_liminf hb',h a b (EReal.coe_lt_coe_iff.mp hb)] with t ht ht'
    exact EReal.coe_le_coe (ht' (EReal.coe_lt_coe_iff.mp ht)).le
  · by_contra! he
    obtain ⟨a,ha,ha'⟩ := EReal.lt_iff_exists_real_btwn.mp he
    obtain ⟨b,hb,hb'⟩ := EReal.lt_iff_exists_real_btwn.mp ha'
    apply hb'.not_ge
    apply limsup_le_of_le (h:=?_)
    filter_upwards [eventually_lt_of_limsup_lt ha,h a b (EReal.coe_lt_coe_iff.mp hb)] with t ht ht'
    exact EReal.coe_le_coe (le_of_not_gt (fun he => (EReal.coe_lt_coe_iff.mp ht).not_ge (ht' he).le))

def heightRate (both : Bool) (δ : ℝ) := δ^2 * Real.log (1/δ) * Real.log (K both δ)
def listRate (ε : ℝ) := 4 * (ε^2 * Real.log (1/ε) * Real.log (Moments.N10 2 ε))

private lemma pos {ε : ℝ} (hp : 0 < ε) : 0 < Moments.N10 2 ε := by
  apply Nat.succ_le_iff.mp
  apply le_csSup (Moments.bounded10 2 hp)
  refine ⟨1,{0},one_ne_zero,?_,?_,by simp⟩
  · simp
  · intro p h h1
    exact False.elim (h.ne_one (Nat.eq_one_of_dvd_one h1))

private lemma logs (both : Bool) {t : ℝ} (ht : 0 < t) :
    Real.log (Moments.N10 2 (sub 1 t)) ≤ Real.log 16 + Real.log (K both t) ∧
    Real.log (K both t) ≤ Real.log 2 + Real.log (Moments.N10 2 (sub 2 t)) := by
  obtain ⟨h1,h2,h3⟩ := comparison ht
  have hl : Moments.N10 2 (sub 1 t) ≤ 16 * K both t := by
    simp only [sub,one_mul]
    cases both <;> omega
  have hu : K both t ≤ 2 * Moments.N10 2 (sub 2 t) := by
    unfold sub
    cases both <;> omega
  have hep : 0 < Moments.N10 2 (sub 1 t) := pos (by unfold sub; positivity)
  have hk : 0 < K both t := by omega
  have heq : 0 < Moments.N10 2 (sub 2 t) := pos (by unfold sub; positivity)
  rw [← Real.log_mul (by norm_num : (16:ℝ) ≠ 0) (by positivity),
    ← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity)]
  exact ⟨Real.log_le_log (by positivity) (by exact_mod_cast hl),
    Real.log_le_log (by positivity) (by exact_mod_cast hu)⟩

private lemma weight_pos {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 0 < weightFn t :=
  mul_pos (by positivity) (Real.log_pos ((one_lt_div ht).mpr ht'))

private lemma left (both : Bool) (a b : ℝ) (h : a < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b < (listRate ∘ sub 1) t → a < heightRate both t := by
  have hL : Tendsto (fun t => factor 1 t * (weightFn t * Real.log 16 + a))
      (𝓝[>] 0) (𝓝 a) := by
    simpa using (factor_tends 1).mul ((scale_tends.mul_const (Real.log 16)).add_const a)
  filter_upwards [self_mem_nhdsWithin,at0.eventually_lt_const zero_lt_one,
    hL.eventually_lt_const h,(factor_tends 1).eventually_const_lt zero_lt_one] with t ht ht' hx hf
  change 0 < t at ht
  change t < 1 at ht'
  intro hh
  by_contra! he
  apply hx.not_ge
  apply hh.le.trans
  have hl := mul_le_mul_of_nonneg_left (logs both ht).1 (weight_pos ht ht').le
  rw [mul_add] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hl.trans (add_le_add_right he _)) hf.le)
  change 4 * (weightFn (sub 1 t) * _) ≤ _
  rw [← mul_assoc,← mul_assoc, factor_scale one_pos ht ht']

private lemma right (both : Bool) (a b : ℝ) (h : a < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b < heightRate both t → a < (listRate ∘ sub 2) t := by
  have hL : Tendsto (fun t => factor 2 t * (b - weightFn t * Real.log 2))
      (𝓝[>] 0) (𝓝 b) := by
    simpa using (factor_tends 2).mul
      ((tendsto_const_nhds (x:=b)).sub (scale_tends.mul_const (Real.log 2)))
  filter_upwards [self_mem_nhdsWithin,at0.eventually_lt_const zero_lt_one,
    hL.eventually_const_lt h,(factor_tends 2).eventually_const_lt zero_lt_one] with t ht ht' hx hf
  change 0 < t at ht
  change t < 1 at ht'
  intro hh
  have hu := mul_le_mul_of_nonneg_left (logs both ht).2 (weight_pos ht ht').le
  rw [mul_add] at hu
  have hl : b - weightFn t * Real.log 2 ≤ weightFn t * Real.log (Moments.N10 2 (sub 2 t)) :=
    sub_le_iff_le_add'.mpr (hh.le.trans hu)
  refine hx.trans_le ((mul_le_mul_of_nonneg_left hl hf.le).trans ?_)
  change _ ≤ 4 * (weightFn (sub 2 t) * _)
  rw [← mul_assoc,← mul_assoc, factor_scale (by norm_num : (0:ℝ) < 2) ht ht']

/-- Equivalence of the normalized lower and upper growth rates. The factor
four is inside the extended-real limit on the list side. -/
theorem rates (both : Bool) :
    (liminf (fun t => (heightRate both t : EReal)) (𝓝[>] 0) =
      liminf (fun t => (listRate t : EReal)) (𝓝[>] 0)) ∧
    (limsup (fun t => (heightRate both t : EReal)) (𝓝[>] 0) =
      limsup (fun t => (listRate t : EReal)) (𝓝[>] 0)) := by
  have h := limits (left both)
  have g := limits (right both)
  have hm (b : ℝ) (hb : 0 < b) :
      Filter.map (fun t => ((listRate ∘ sub b) t : EReal)) (𝓝[>] 0) =
        Filter.map (fun t => (listRate t : EReal)) (𝓝[>] 0) := by
    calc
      _ = Filter.map (fun t => (listRate t : EReal)) (Filter.map (sub b) (𝓝[>] 0)) :=
        (Filter.map_map).symm
      _ = _ := by rw [map_sub b hb]
  unfold liminf limsup at *
  rw [hm 1 one_pos] at h
  rw [hm 2 (by norm_num)] at g
  exact ⟨le_antisymm g.1 h.1,le_antisymm g.2 h.2⟩

theorem threshold_lower (both : Bool) :
    (↑((2:ℝ)*(Real.log 2)^2) : EReal) ≤
      liminf (fun t => (heightRate both t : EReal)) (𝓝[>] 0) := by
  rw [(rates both).1]
  by_contra! h
  obtain ⟨a,hl,hu⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have ha : (↑(a/4) : EReal) < (↑(((Real.log ((2:ℕ):ℝ))^2/2 : ℝ)) : EReal) := by
    apply EReal.coe_lt_coe_iff.mpr
    have := EReal.coe_lt_coe_iff.mp hu
    push_cast
    linarith
  apply hl.not_ge
  apply le_liminf_of_le (h:=?_)
  filter_upwards [eventually_lt_of_lt_liminf (ha.trans_le (Moments.liminf_10 (by decide : 2 ≤ 2)))]
    with t ht
  apply EReal.coe_le_coe
  unfold listRate
  linarith only [EReal.coe_lt_coe_iff.mp ht]

#print axioms rates
#print axioms threshold_lower
end Squares
