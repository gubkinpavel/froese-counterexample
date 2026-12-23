module

public import Froese.PhiCount

/-!
# Theorem 1.1: `θ±` are continuity points

In a small sector about `θ₋` or `θ₊` the function `Φ_V` has finitely many zeros, because the large
zeros in the variable `z = -k²/5` lie within distance `1/10` of the real axis.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ENNReal

namespace Froese

/-- If the number of zeros in a sector about `θ` is bounded, `θ` is a continuity angle. -/
theorem isContinuityAngle_of_bounded {F : ℂ → ℂ} {θ η₀ : ℝ} (hη : 0 < η₀) {N : ℕ∞} (hN : N ≠ ⊤)
    (h : ∀ r, zeroCount F (sector r (θ - η₀) (θ + η₀)) ≤ N) : IsContinuityAngle F 2 θ := by
  have hlim : Tendsto (fun r : ℝ => (N : ℝ≥0∞) / ENNReal.ofReal (r ^ (2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (2 : ℝ))) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop two_pos)
    have h2 := ENNReal.Tendsto.const_div (a := (N : ℝ≥0∞)) h1 (Or.inr (by simpa using hN))
    simpa using h2
  refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hη] with η hη'
  symm
  refine le_antisymm ?_ zero_le
  rw [← hlim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun r => ?_)
  refine ENNReal.div_le_div_right ?_ _
  exact ENat.toENNReal_le.2 ((zeroCount_mono F
    (sector_mono le_rfl (by linarith [hη'.2]) (by linarith [hη'.2]))).trans (h r))

/-- Finitely many zeros of `Φ_V` at angular distance at least `ε/2` from `-π/2`. -/
theorem phi_zeros_away {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.pi / 4) :
    ∃ R : ℝ, ∀ t θ : ℝ, 0 < t → ε ≤ |2 * θ + Real.pi| → |2 * θ + Real.pi| ≤ Real.pi / 4 + ε →
      Phi pot (t * cexp (θ * I)) = 0 → t < R := by
  obtain ⟨N, X, root, hX, hroot, -, hall⟩ := cosG_roots
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi / 4 + ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε (by linarith)
  refine ⟨1 + 5 * X / Real.cos (Real.pi / 4 + ε) + 1 / Real.sin ε, fun t θ ht h1 h2 h0 => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have p1 : 0 < 5 * X / Real.cos (Real.pi / 4 + ε) := by positivity
  have p2 : 0 < 1 / Real.sin ε := by positivity
  have ht1 : 1 ≤ t := by linarith
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hre : X ≤ (-((t : ℂ) * cexp (θ * I)) ^ 2 / 5).re := by
    rw [zvar_re, ← Real.cos_abs (2 * θ + Real.pi)]
    have h3 : Real.cos (Real.pi / 4 + ε) ≤ Real.cos |2 * θ + Real.pi| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) h2
    calc X = 5 * X / Real.cos (Real.pi / 4 + ε) / 5 * Real.cos (Real.pi / 4 + ε) := by
          rw [div_div, mul_comm (Real.cos _) 5, ← div_div, mul_div_cancel_left₀ X (by norm_num),
            div_mul_cancel₀ X hc.ne']
      _ ≤ t ^ 2 / 5 * Real.cos |2 * θ + Real.pi| := by gcongr; linarith
  obtain ⟨n, s, hn, hz⟩ := hall _ hre (by rw [← Phi_pot]; exact h0)
  have h3 := (abs_im_le_norm _).trans_lt (hroot n s hn).2.1
  rw [← hz, sub_im, ofReal_im, sub_zero, zvar_im, abs_mul, abs_of_pos (by positivity)] at h3
  have h4 : Real.sin ε ≤ |Real.sin (2 * θ + Real.pi)| := by
    have h5 : |Real.sin (2 * θ + Real.pi)| = Real.sin |2 * θ + Real.pi| := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
    rw [h5]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  have h6 : 1 ≤ t * Real.sin ε := by
    have : 1 / Real.sin ε ≤ t := by linarith
    rwa [div_le_iff₀ hs] at this
  have h7 : t ^ 2 / 5 * Real.sin ε ≤ t ^ 2 / 5 * |Real.sin (2 * θ + Real.pi)| := by gcongr
  nlinarith

theorem phi_continuityAngles' (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    IsContinuityAngle (Phi pot) 2 (thetaMinus ε) ∧
      IsContinuityAngle (Phi pot) 2 (thetaPlus ε) := by
  have hε4 := hε'.trans arctan_third_lt
  obtain ⟨R, hR⟩ := phi_zeros_away hε hε4
  set η := min (ε / 2) ((Real.pi / 4 - ε) / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ (Real.pi / 4 - ε) / 2 := min_le_right _ _
  have hfin := zeroCount_ne_top differentiable_Phi ⟨0, Phi_pot_zero_ne⟩
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := R))
  have key : ∀ θ₀, (∀ θ, θ₀ - η < θ → θ < θ₀ + η →
      ε ≤ |2 * θ + Real.pi| ∧ |2 * θ + Real.pi| ≤ Real.pi / 4 + ε) →
      IsContinuityAngle (Phi pot) 2 θ₀ := by
    intro θ₀ h
    refine isContinuityAngle_of_bounded hη0 hfin fun r => zeroCount_le_of_zeros ?_
    rintro z ⟨t, θ, ht, -, h1, h2, rfl⟩ h0
    have := hR t θ ht (h θ h1 h2).1 (h θ h1 h2).2 h0
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos ht] using this
  constructor
  · refine key _ fun θ h1 h2 => ?_
    unfold thetaMinus at h1 h2
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · refine key _ fun θ h1 h2 => ?_
    unfold thetaPlus at h1 h2
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

end Froese
