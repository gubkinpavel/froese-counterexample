module

public import Mathlib

/-!
# Holomorphic dependence of integrals on a parameter
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace Froese

/-- An integral of holomorphic functions with a locally uniform integrable majorant is
holomorphic. -/
theorem differentiableOn_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℂ → α → ℂ} {U : Set ℂ} (hU : IsOpen U) (hm : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hd : ∀ a, DifferentiableOn ℂ (fun z => F z a) U)
    (hb : ∀ z₀ ∈ U, ∃ ε > 0, ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ z ∈ ball z₀ ε, ∀ a, ‖F z a‖ ≤ bound a) :
    DifferentiableOn ℂ (fun z => ∫ a, F z a ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨ε₁, hε₁, bound, hbi, hbd⟩ := hb z₀ hz₀
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  set ε := min ε₁ ε₂ with hεdef
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hsub : ∀ z ∈ ball z₀ (ε / 2), closedBall z (ε / 4) ⊆ ball z₀ ε := by
    intro z hz w hw
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w z z₀]
  have hU' : ball z₀ ε ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hball
  have hdiff : ∀ a, ∀ z ∈ ball z₀ ε, HasDerivAt (fun z => F z a) (deriv (fun z => F z a) z) z :=
    fun a z hz => ((hd a).differentiableAt (hU.mem_nhds (hU' hz))).hasDerivAt
  have hsm : ball z₀ (ε / 2) ⊆ ball z₀ ε := ball_subset_ball (by linarith)
  have hF' : AEStronglyMeasurable (fun a => deriv (fun z => F z a) z₀) μ := by
    set u : ℕ → ℂ := fun n => z₀ + ((ε / 2 : ℝ) : ℂ) * (1 / ((n : ℂ) + 1)) with hu
    have hu0 : Tendsto u atTop (𝓝 z₀) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul ((ε / 2 : ℝ) : ℂ)
      simpa [hu] using this.const_add z₀
    have hne : ∀ n, u n ≠ z₀ := by
      intro n h
      have h1 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos hε).ne'
      have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      simp [hu, hε.ne', h2] at h
    have hu1 : Tendsto u atTop (𝓝[≠] z₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hu0, Eventually.of_forall hne⟩
    have hev : ∀ᶠ n in atTop, u n ∈ U := hu0.eventually (hU.mem_nhds hz₀)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a => slope (fun z => F z a) z₀ (u (n + N))) (fun n => ?_)
      (Eventually.of_forall fun a => ?_)
    · simp only [slope_def_field, div_eq_mul_inv]
      exact ((hm _ (hN _ (by omega))).sub (hm _ hz₀)).mul_const _
    · exact ((hdiff a z₀ (mem_ball_self hε)).tendsto_slope.comp hu1).comp (tendsto_add_atTop_nat N)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F)
    (F' := fun z a => deriv (fun z => F z a) z) (bound := fun a => bound a / (ε / 4))
    (ball_mem_nhds z₀ (half_pos hε))
    (eventually_of_mem (hU.mem_nhds hz₀) hm)
    (hbi.mono' (hm z₀ hz₀) (Eventually.of_forall (hbd z₀ (mem_ball_self hε₁)))) hF'
    (Eventually.of_forall fun a z hz => ?_) (hbi.div_const _)
    (Eventually.of_forall fun a z hz => hdiff a z (hsm hz))
  · exact key.2.differentiableAt.differentiableWithinAt
  · refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_ fun w hw =>
      hbd w (ball_subset_ball (min_le_left _ _) (hsub z hz (sphere_subset_closedBall hw))) a
    exact ((hd a).mono ((hsub z hz).trans hU')).diffContOnCl_ball subset_rfl

end Froese
