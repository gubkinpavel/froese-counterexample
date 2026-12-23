module

public import Froese.ZeroCount

/-!
# Continuity angles and atoms of the angular distribution

If the zeros of `F` have an asymptotic angular distribution `μ`, then `θ` is a continuity angle in
the sense of `IsContinuityAngle` exactly when `μ {e^{iθ}} = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal NNReal

namespace Froese

theorem circle_exp_arg_mul {t φ : ℝ} (ht : 0 < t) :
    Circle.exp (arg (t * cexp (φ * I))) = Circle.exp φ := by
  rw [Complex.arg_ofReal_mul ht, ← Circle.coe_exp, Circle.exp_arg]

theorem eq_norm_mul_circle (z : ℂ) : z = ‖z‖ * (Circle.exp (arg z) : ℂ) := by
  rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- Near `e^{iθ}` points of the circle have arguments near `θ`. -/
theorem exists_arc (θ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ ω : Circle,
    dist ω (Circle.exp θ) < δ → ∃ φ, θ - η < φ ∧ φ < θ + η ∧ ω = Circle.exp φ := by
  have hc : ContinuousAt (fun ω : Circle => arg ((ω / Circle.exp θ : Circle) : ℂ))
      (Circle.exp θ) := by
    refine ContinuousAt.comp (g := arg) ?_ (by fun_prop)
    rw [div_self', Circle.coe_one]
    exact Complex.continuousAt_arg one_mem_slitPlane
  have h0 : arg ((Circle.exp θ / Circle.exp θ : Circle) : ℂ) = 0 := by simp
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc η hη
  refine ⟨δ, hδ, fun ω hω => ?_⟩
  have h1 := h hω
  rw [h0, Real.dist_eq, sub_zero] at h1
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  refine ⟨θ + arg ((ω / Circle.exp θ : Circle) : ℂ), by linarith, by linarith, ?_⟩
  rw [Circle.exp_add, Circle.exp_arg]
  simp

/-- The sum in the definition of `HasAngularDistribution`. -/
theorem tsum_angular (F : ℂ → ℂ) (g : C(Circle, ℝ≥0)) (r : ℝ) :
    ∑' z : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r},
        (analyticOrderAt F z : ℝ≥0∞) * (g (Circle.exp (arg z)) : ℝ≥0∞) =
      ∑' z : ℂ, {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r}.indicator
        (fun z => (analyticOrderAt F z : ℝ≥0∞) * (g (Circle.exp (arg z)) : ℝ≥0∞)) z :=
  tsum_subtype _ fun z => (analyticOrderAt F z : ℝ≥0∞) * (g (Circle.exp (arg z)) : ℝ≥0∞)

/-- The density in a sector is at most the mean of `g`, if `g ≥ 1` on the arc. -/
theorem zeroCount_le_tsum {F : ℂ → ℂ} {g : C(Circle, ℝ≥0)} {α β : ℝ}
    (hg : ∀ φ, α < φ → φ < β → 1 ≤ g (Circle.exp φ)) (r : ℝ) :
    (zeroCount F (sector r α β) : ℝ≥0∞) ≤ ∑' z : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r},
        (analyticOrderAt F z : ℝ≥0∞) * (g (Circle.exp (arg z)) : ℝ≥0∞) := by
  rw [tsum_angular, zeroCount_toENNReal]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ sector r α β
  · have h1 : z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r} :=
      ⟨norm_pos_of_mem_sector hz, by simpa using sector_subset_ball _ _ _ hz⟩
    rw [indicator_of_mem hz, indicator_of_mem h1]
    obtain ⟨t, φ, ht, -, h2, h3, rfl⟩ := hz
    rw [circle_exp_arg_mul ht]
    exact le_mul_of_one_le_right zero_le (ENNReal.one_le_coe_iff.2 (hg φ h2 h3))
  · rw [indicator_of_notMem hz]; exact zero_le

/-- The mean of `g` is at most the density in a sector, if `g ≤ 1` is supported in the arc. -/
theorem tsum_le_zeroCount {F : ℂ → ℂ} {g : C(Circle, ℝ≥0)} {α β : ℝ} (hg1 : ∀ ω, g ω ≤ 1)
    (hg : ∀ ω, g ω ≠ 0 → ∃ φ, α < φ ∧ φ < β ∧ ω = Circle.exp φ) (r : ℝ) :
    ∑' z : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r},
        (analyticOrderAt F z : ℝ≥0∞) * (g (Circle.exp (arg z)) : ℝ≥0∞) ≤
      (zeroCount F (sector r α β) : ℝ≥0∞) := by
  rw [tsum_angular, zeroCount_toENNReal]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r}
  · rw [indicator_of_mem hz]
    by_cases h0 : g (Circle.exp (arg z)) = 0
    · simp [h0]
    · obtain ⟨φ, h1, h2, h3⟩ := hg _ h0
      have hs : z ∈ sector r α β := by
        refine ⟨‖z‖, φ, hz.1, hz.2, h1, h2, ?_⟩
        rw [← Circle.coe_exp, ← h3]
        exact eq_norm_mul_circle z
      rw [indicator_of_mem hs]
      exact mul_le_of_le_one_right zero_le (ENNReal.coe_le_one_iff.2 (hg1 _))
  · rw [indicator_of_notMem hz]; exact zero_le

/-- The bump `(c - c·dist(ω, e)/δ)₊` on the circle. -/
def bump (c δ : ℝ) (e : Circle) : C(Circle, ℝ≥0) :=
  ⟨fun ω => Real.toNNReal (c - c * dist ω e / δ), by fun_prop⟩

theorem bump_ne_zero {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) {e ω : Circle} (h : bump c δ e ω ≠ 0) :
    dist ω e < δ := by
  have h1 : 0 < c - c * dist ω e / δ := by
    by_contra hle
    exact h (Real.toNNReal_eq_zero.2 (not_lt.1 hle))
  rw [sub_pos, div_lt_iff₀ hδ] at h1
  exact lt_of_mul_lt_mul_left h1 hc.le

theorem bump_le {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (e ω : Circle) :
    bump c δ e ω ≤ Real.toNNReal c :=
  Real.toNNReal_le_toNNReal (sub_le_self _ (by positivity))

theorem isContinuityAngle_iff' (F : ℂ → ℂ) (ρ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : HasAngularDistribution F ρ μ) (θ : ℝ) :
    IsContinuityAngle F ρ θ ↔ μ {Circle.exp θ} = 0 := by
  set e := Circle.exp θ with he
  constructor
  · intro h
    refine le_antisymm (ge_of_tendsto h ?_) zero_le
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨δ, hδ, harc⟩ := exists_arc θ (show 0 < η from hη)
    have h1 : μ {e} ≤ ∫⁻ ω, (bump 1 δ e ω : ℝ≥0∞) ∂μ := by
      rw [← lintegral_indicator_one (measurableSet_singleton e)]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω = e
      · subst hω; simp [bump]
      · rw [indicator_of_notMem (by simpa using hω)]; exact zero_le
    refine h1.trans ?_
    rw [← (hμ (bump 1 δ e)).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun r => ENNReal.div_le_div_right ?_ _)
    exact tsum_le_zeroCount (fun ω => by simpa using bump_le zero_le_one hδ e ω)
      (fun ω hω => harc ω (bump_ne_zero one_pos hδ hω)) r
  · intro h
    have hlim : Tendsto (fun δ => 2 * μ (Metric.cthickening δ {e})) (𝓝 0) (𝓝 0) := by
      have h1 := tendsto_measure_cthickening_of_isClosed (μ := μ) (s := {e})
        ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
      rw [h] at h1
      simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)
    rw [IsContinuityAngle, ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h2 := (ENNReal.tendsto_nhds_zero.1 hlim) ε hε
    obtain ⟨δ, h2, hδ⟩ := ((h2.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    have hδ0 : 0 < δ := hδ
    obtain ⟨η₀, hη₀, hcont⟩ := Metric.continuousAt_iff.1
      (Circle.exp.continuous.continuousAt (x := θ)) (δ / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
    refine le_trans ?_ h2
    have h3 : ∫⁻ ω, (bump 2 δ e ω : ℝ≥0∞) ∂μ ≤ 2 * μ (Metric.cthickening δ {e}) := by
      rw [← lintegral_indicator_const Metric.isClosed_cthickening.measurableSet]
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ Metric.cthickening δ {e}
      · rw [indicator_of_mem hω]
        have := bump_le zero_le_two hδ0 e ω
        simp only [Real.toNNReal_ofNat] at this
        exact ENNReal.coe_le_coe.2 this
      · rw [indicator_of_notMem hω]
        have : bump 2 δ e ω = 0 := by
          by_contra h0
          exact hω (Metric.mem_cthickening_of_dist_le ω e δ _ (mem_singleton e)
            (bump_ne_zero two_pos hδ0 h0).le)
        simp [this]
    refine le_trans ?_ h3
    rw [← (hμ (bump 2 δ e)).limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun r => ENNReal.div_le_div_right ?_ _)
    refine zeroCount_le_tsum (fun φ h4 h5 => ?_) r
    have h6 : dist (Circle.exp φ) e < δ / 2 := by
      refine hcont ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hη.2]
    change (1 : ℝ≥0) ≤ Real.toNNReal _
    rw [Real.one_le_toNNReal, le_sub_comm, div_le_iff₀ hδ0]
    linarith

end Froese
