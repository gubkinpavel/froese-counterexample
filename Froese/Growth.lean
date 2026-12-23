module

public import Froese.FourierBounds

/-!
# Theorem 1.1: order, type and completely regular growth of `V̂`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal

namespace Froese

/-- The type `1/(4√5)`. -/
def tauV : ℝ := 1 / (4 * √5)

theorem tauV_pos : 0 < tauV := by unfold tauV; positivity

theorem indV_le (θ : ℝ) : indV θ ≤ tauV := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √5 := by positivity
  have e : tauV = √5 / 20 := by
    rw [tauV, div_eq_div_iff (by positivity) (by norm_num)]; linarith
  rw [indV, e]
  have h1 := Real.sin_sq_add_cos_sq (2 * θ)
  have h2 := sq_abs (Real.sin (2 * θ))
  have h3 : -Real.cos (2 * θ) + 2 * |Real.sin (2 * θ)| ≤ √5 := by
    apply le_of_sq_le_sq _ h0.le
    nlinarith [sq_nonneg (2 * Real.cos (2 * θ) + |Real.sin (2 * θ)|)]
  linarith

/-- The direction of maximal growth. -/
theorem exists_max_direction : ∃ θ : ℝ, Real.cos (2 * θ) = -(1 / √5) ∧
    Real.sin (2 * θ) = 2 / √5 ∧ indV θ = tauV := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √5 := by positivity
  have hz : (-1 + 2 * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  have hn : ‖(-1 + 2 * I : ℂ)‖ = √5 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; norm_num
  have h1 : Real.cos (2 * (arg (-1 + 2 * I) / 2)) = -(1 / √5) := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Complex.cos_arg hz, hn]; simp [neg_div]
  have h2 : Real.sin (2 * (arg (-1 + 2 * I) / 2)) = 2 / √5 := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Complex.sin_arg, hn]; simp
  refine ⟨arg (-1 + 2 * I) / 2, h1, h2, ?_⟩
  rw [indV, h1, h2, abs_of_pos (by positivity), tauV]
  field_simp
  norm_num

theorem sphere_param {r : ℝ} {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    z = r * cexp (arg z * I) := by
  rw [← mem_sphere_zero_iff_norm.1 hz, Complex.norm_mul_exp_arg_mul_I]

theorem maxModulus_le {r : ℝ} (hr : 0 ≤ r) :
    (∀ z ∈ Metric.sphere (0 : ℂ) r, ‖fourierC pot z‖ ≤ ampA * Real.exp (r ^ 2 * tauV)) ∧
      maxModulus (fourierC pot) r ≤ ampA * Real.exp (r ^ 2 * tauV) := by
  have hA := ampA_pos
  have h1 : ∀ z ∈ Metric.sphere (0 : ℂ) r,
      ‖fourierC pot z‖ ≤ ampA * Real.exp (r ^ 2 * tauV) := by
    intro z hz
    rw [sphere_param hz]
    refine (norm_fourier_le r _).trans ?_
    gcongr
    exact indV_le _
  refine ⟨h1, csSup_le ((NormedSpace.sphere_nonempty.2 hr).image _) ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact h1 z hz

theorem le_maxModulus {r : ℝ} (hr : 5 * √5 ≤ r ^ 2) (hr0 : 0 ≤ r) :
    ampA / 4 * Real.exp (r ^ 2 * tauV) ≤ maxModulus (fourierC pot) r := by
  obtain ⟨θ, h1, h2, h3⟩ := exists_max_direction
  have h0 : 0 < √5 := by positivity
  have him : 1 ≤ |(cosArg r θ).im| := by
    rw [cosArg_im, h2, abs_of_nonneg (by positivity), div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith
  have h4 : ampA / 4 * Real.exp (r ^ 2 * tauV) ≤ ‖fourierC pot (r * cexp (θ * I))‖ := by
    rw [norm_fourier_eq, ← h3, ← exp_indV]
    have h5 := norm_cos_ge_of_im him
    have hA := ampA_pos
    calc _ = ampA * Real.exp (-(r ^ 2 / 20 * Real.cos (2 * θ))) *
          (1 / 4 * Real.exp |(cosArg r θ).im|) := by ring
      _ ≤ _ := by gcongr
  refine h4.trans (le_csSup ⟨ampA * Real.exp (r ^ 2 * tauV), ?_⟩ ⟨r * cexp (θ * I), ?_, rfl⟩)
  · rintro _ ⟨z, hz, rfl⟩
    exact (maxModulus_le hr0).1 z hz
  · simp [abs_of_nonneg hr0]

theorem tendsto_const_div_sq (C : ℝ) : Tendsto (fun r : ℝ => C / r ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

theorem tendsto_log_maxModulus :
    Tendsto (fun r : ℝ => Real.log (maxModulus (fourierC pot) r) / r ^ 2) atTop (𝓝 tauV) := by
  have hA := ampA_pos
  have h1 : Tendsto (fun r : ℝ => tauV + Real.log (ampA / 4) / r ^ 2) atTop (𝓝 tauV) := by
    simpa using (tendsto_const_div_sq (Real.log (ampA / 4))).const_add tauV
  have h2 : Tendsto (fun r : ℝ => tauV + Real.log ampA / r ^ 2) atTop (𝓝 tauV) := by
    simpa using (tendsto_const_div_sq (Real.log ampA)).const_add tauV
  have hev : ∀ᶠ r : ℝ in atTop, 0 < r ∧ 5 * √5 ≤ r ^ 2 :=
    (eventually_gt_atTop 0).and ((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hev] with r ⟨hr, hr2⟩
    have h3 := Real.log_le_log (by positivity) (le_maxModulus hr2 hr.le)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h3
    rw [le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith
  · filter_upwards [hev] with r ⟨hr, hr2⟩
    have h0 : 0 < maxModulus (fourierC pot) r :=
      lt_of_lt_of_le (by positivity) (le_maxModulus hr2 hr.le)
    have h3 := Real.log_le_log h0 (maxModulus_le hr.le).2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h3
    rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    linarith

theorem hasType_fourier : HasType (fourierC pot) 2 tauV := by
  have h := (continuous_coe_real_ereal.tendsto tauV).comp tendsto_log_maxModulus
  rw [HasType]
  refine Eq.trans ?_ h.limsup_eq
  simp only [Real.rpow_two]
  rfl

theorem hasOrder_fourier : HasOrder (fourierC pot) 2 := by
  have h1 : Tendsto (fun r : ℝ => 2 + Real.log (Real.log (maxModulus (fourierC pot) r) / r ^ 2) /
      Real.log r) atTop (𝓝 2) := by
    have h2 := (tendsto_log_maxModulus.log tauV_pos.ne').div_atTop Real.tendsto_log_atTop
    simpa using h2.const_add 2
  have h2 : Tendsto (fun r : ℝ => Real.log (Real.log (maxModulus (fourierC pot) r)) / Real.log r)
      atTop (𝓝 2) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1,
      tendsto_log_maxModulus.eventually (lt_mem_nhds tauV_pos)] with r hr hpos
    have hr0 : 0 < r := by linarith
    have hl : 0 < Real.log r := Real.log_pos hr
    have h3 : 0 < Real.log (maxModulus (fourierC pot) r) := by
      by_contra hle
      exact absurd hpos (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) (by positivity)))
    rw [Real.log_div h3.ne' (by positivity), Real.log_pow]
    push_cast
    field_simp
    ring
  exact ((continuous_coe_real_ereal.tendsto (2 : ℝ)).comp h2).limsup_eq

/-- The logarithm of `V̂` outside the exceptional set. -/
theorem log_fourier_bounds {r : ℝ} (hr : 1 ≤ r) (hE : r ∉ excE) (θ : ℝ) :
    fourierC pot (r * cexp (θ * I)) ≠ 0 ∧
    |r ^ (-2 : ℝ) * Real.log ‖fourierC pot (r * cexp (θ * I))‖ - indV θ| ≤
      (|Real.log ampA| + |Real.log (ampA / 800)|) / r ^ 2 + 8 * (Real.log r / r ^ 2) := by
  have hA := ampA_pos
  have hr0 : 0 < r := by linarith
  have h1 := norm_fourier_ge hr hE θ
  have h2 := norm_fourier_le r θ
  have h0 : 0 < ‖fourierC pot (r * cexp (θ * I))‖ := lt_of_lt_of_le (by positivity) h1
  refine ⟨norm_pos_iff.1 h0, ?_⟩
  have l1 := Real.log_le_log (by positivity) h1
  have l2 := Real.log_le_log h0 h2
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at l1 l2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow] at l1
  push_cast at l1
  have hlog := Real.log_nonneg hr
  set L := Real.log ‖fourierC pot (r * cexp (θ * I))‖
  have e : r ^ (-2 : ℝ) * L - indV θ = (L - r ^ 2 * indV θ) / r ^ 2 := by
    rw [Real.rpow_neg hr0.le, Real.rpow_two]; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < r ^ 2), ← mul_div_assoc, ← add_div]
  gcongr
  have a1 := le_abs_self (Real.log ampA)
  have a2 := neg_abs_le (Real.log (ampA / 800))
  have a3 := abs_nonneg (Real.log ampA)
  have a4 := abs_nonneg (Real.log (ampA / 800))
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem tendsto_growth_error (C : ℝ) :
    Tendsto (fun r : ℝ => C / r ^ 2 + 8 * (Real.log r / r ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => Real.log r / r ^ 2) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (r := 2) two_pos).tendsto_div_nhds_zero
    simpa only [Real.rpow_two] using this
  simpa using (tendsto_const_div_sq C).add (h1.const_mul 8)

theorem frequently_notMem_excE : ∃ᶠ r : ℝ in atTop, r ∉ excE := by
  intro h
  simp only [not_not] at h
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  have : volume (Ici R) ≤ volume excE := measure_mono fun r hr => hR r hr
  rw [Real.volume_Ici] at this
  exact volume_excE (top_le_iff.1 this)

/-- `indV` is the indicator of `V̂`. -/
theorem limsup_fourier (θ : ℝ) : limsup (fun r : ℝ => ((r ^ (-2 : ℝ) : ℝ) : EReal) *
    ENNReal.log ‖fourierC pot (r * cexp (θ * I))‖ₑ) atTop = (indV θ : EReal) := by
  have hA := ampA_pos
  refine le_antisymm ?_ ?_
  · have h1 : Tendsto (fun r : ℝ => ((indV θ + Real.log ampA / r ^ 2 : ℝ) : EReal)) atTop
        (𝓝 (indV θ : EReal)) := by
      have := (tendsto_const_div_sq (Real.log ampA)).const_add (indV θ)
      rw [add_zero] at this
      exact (continuous_coe_real_ereal.tendsto _).comp this
    rw [← h1.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have h2 : ENNReal.log ‖fourierC pot (r * cexp (θ * I))‖ₑ ≤
        ((Real.log ampA + r ^ 2 * indV θ : ℝ) : EReal) := by
      have h3 : Real.log (ampA * Real.exp (r ^ 2 * indV θ)) = Real.log ampA + r ^ 2 * indV θ := by
        rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [← h3, ← ENNReal.log_ofReal_of_pos (by positivity), ← ofReal_norm]
      exact ENNReal.log_monotone (ENNReal.ofReal_le_ofReal (norm_fourier_le r θ))
    have h4 : (0 : EReal) ≤ ((r ^ (-2 : ℝ) : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (Real.rpow_pos_of_pos hr _).le
    refine (mul_le_mul_of_nonneg_left h2 h4).trans (le_of_eq ?_)
    rw [← EReal.coe_mul]
    congr 1
    rw [Real.rpow_neg hr.le, Real.rpow_two]
    field_simp
    ring
  · refine le_of_forall_lt fun b hb => ?_
    obtain ⟨c, hbc, hcθ⟩ := EReal.lt_iff_exists_real_btwn.1 hb
    refine lt_of_lt_of_le hbc (le_limsup_of_frequently_le ?_)
    have hc : 0 < indV θ - c := sub_pos.2 (EReal.coe_lt_coe_iff.1 hcθ)
    have hev := ((tendsto_growth_error (|Real.log ampA| + |Real.log (ampA / 800)|)).eventually
      (gt_mem_nhds hc)).and (eventually_ge_atTop 1)
    refine (frequently_notMem_excE.and_eventually hev).mono fun r ⟨hE, h1, hr⟩ => ?_
    obtain ⟨h2, h3⟩ := log_fourier_bounds hr hE θ
    have h4 : ENNReal.log ‖fourierC pot (r * cexp (θ * I))‖ₑ =
        ((Real.log ‖fourierC pot (r * cexp (θ * I))‖ : ℝ) : EReal) := by
      rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 h2)]
    rw [h4, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    linarith [(abs_le.1 h3).1]

theorem completelyRegularGrowth_fourier : CompletelyRegularGrowth (fourierC pot) 2 := by
  refine ⟨indV, excE, measurableSet_excE, ?_, limsup_fourier, fun ε hε => ?_⟩
  · have h1 : Tendsto (fun R : ℝ => volume excE / ENNReal.ofReal R) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_div (a := volume excE) ENNReal.tendsto_ofReal_atTop
        (Or.inr volume_excE)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun R => ENNReal.div_le_div_right (measure_mono inter_subset_left) _
  · filter_upwards [(tendsto_growth_error (|Real.log ampA| + |Real.log (ampA / 800)|)).eventually
      (gt_mem_nhds hε), eventually_ge_atTop 1] with r h1 hr hE θ
    obtain ⟨h2, h3⟩ := log_fourier_bounds hr hE θ
    exact ⟨h2, h3.trans_lt h1⟩

theorem fourier_growth' :
    HasOrder (fourierC pot) 2 ∧ HasType (fourierC pot) 2 (1 / (4 * √5)) ∧
      CompletelyRegularGrowth (fourierC pot) 2 :=
  ⟨hasOrder_fourier, hasType_fourier, completelyRegularGrowth_fourier⟩

end Froese
