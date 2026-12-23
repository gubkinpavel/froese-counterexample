module

public import Froese.DetAsymptotics

/-!
# Theorem 1.2 in the sectors `S_ε`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

theorem tan_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    0 < Real.tan ε ∧ Real.tan ε < 1 / 3 ∧ ε < Real.pi / 2 := by
  have h1 : ε < Real.pi / 2 := hε'.trans (Real.arctan_lt_pi_div_two _)
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hε h1, ?_, h1⟩
  have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
    (Real.arctan_lt_pi_div_two (1 / 3)) hε'
  rwa [Real.tan_arctan] at this

/-- The sector in terms of `λ = ik`. -/
theorem sector_lambda {ε r θ : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3))
    (h1 : thetaMinus ε ≤ θ) (h2 : θ ≤ thetaPlus ε) :
    0 < (I * (r * cexp (θ * I))).re ∧
      |(I * (r * cexp (θ * I))).im| ≤ Real.tan ε * (I * (r * cexp (θ * I))).re := by
  obtain ⟨-, -, hπ⟩ := tan_bounds hε hε'
  unfold thetaMinus at h1
  unfold thetaPlus at h2
  set δ := θ + Real.pi / 2 with hδ
  have hδ1 : |δ| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : (I * (r * cexp (θ * I))).re = r * Real.cos δ := by
    rw [hδ, Real.cos_add_pi_div_two]
    simp [Complex.exp_ofReal_mul_I_im]
  have e2 : (I * (r * cexp (θ * I))).im = r * Real.sin δ := by
    rw [hδ, Real.sin_add_pi_div_two]
    simp [Complex.exp_ofReal_mul_I_re]
  obtain ⟨h3, h4⟩ := abs_le.1 hδ1
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [e1, e2]
  refine ⟨by positivity, ?_⟩
  have h5 : |Real.sin δ| ≤ Real.tan ε * Real.cos δ := by
    rw [← div_le_iff₀ hcos]
    have h6 : Real.tan δ ≤ Real.tan ε :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h4
    have h7 : Real.tan (-δ) ≤ Real.tan ε :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    rw [Real.tan_neg] at h7
    rw [Real.tan_eq_sin_div_cos δ] at h6 h7
    rw [div_le_iff₀ hcos] at h6 ⊢
    rw [← neg_div, div_le_iff₀ hcos] at h7
    exact abs_le.2 ⟨by linarith, h6⟩
  rw [abs_mul, abs_of_pos hr]
  nlinarith

theorem fredholmD_asymptotics' (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ C R : ℝ, 0 < R ∧ ∀ k ∈ closedSector ε, R ≤ ‖k‖ →
      ‖fredholmD pot k / (Real.pi / (800 * k ^ 6) * cexp (-k ^ 2)) - 1‖ ≤ C / ‖k‖ := by
  obtain ⟨t0, t1, -⟩ := tan_bounds hε hε'
  obtain ⟨C, R, hR, h⟩ := fredholmD_asymptotics_aux t0 t1
  refine ⟨C, R, by linarith, fun k hk hRk => ?_⟩
  obtain ⟨hk0, h1, h2⟩ := hk
  have := sector_lambda (norm_pos_iff.2 hk0) hε hε' h1 h2
  rw [Complex.norm_mul_exp_arg_mul_I] at this
  exact h k this.1 this.2 hRk

/-- Points of the open sector lie in `S_ε`. -/
theorem sector_subset_closedSector {ε : ℝ} (hε' : ε < Real.arctan (1 / 3)) (r : ℝ) :
    sector r (thetaMinus ε) (thetaPlus ε) ⊆ closedSector ε := by
  have h0 : ε < Real.pi / 2 := hε'.trans (Real.arctan_lt_pi_div_two _)
  rintro z ⟨t, θ, ht, -, h1, h2, rfl⟩
  have ha : arg (t * cexp (θ * I)) = θ := by
    unfold thetaMinus at h1
    unfold thetaPlus at h2
    rw [Complex.exp_mul_I]
    exact Complex.arg_mul_cos_add_sin_mul_I ht ⟨by linarith, by linarith [Real.pi_pos]⟩
  refine ⟨?_, by rw [ha]; exact h1.le, by rw [ha]; exact h2.le⟩
  exact mul_ne_zero (by exact_mod_cast ht.ne') (Complex.exp_ne_zero _)

/-- `D` does not vanish at the points of `S_ε` of large modulus. -/
theorem fredholmD_ne_zero (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ R : ℝ, 0 < R ∧ ∀ k ∈ closedSector ε, R ≤ ‖k‖ → fredholmD pot k ≠ 0 := by
  obtain ⟨C, R, hR, h⟩ := fredholmD_asymptotics' ε hε hε'
  refine ⟨R + |C| + 1, by positivity, fun k hk hRk h0 => ?_⟩
  have h1 := h k hk (by linarith [abs_nonneg C])
  rw [h0, zero_div, zero_sub, norm_neg, norm_one, le_div_iff₀ (by linarith [abs_nonneg C])] at h1
  linarith [le_abs_self C]

theorem exists_fredholmD_ne_zero : ∃ k ≠ 0, fredholmD pot k ≠ 0 := by
  have h0 : 0 < Real.arctan (1 / 3) := Real.arctan_pos.2 (by norm_num)
  obtain ⟨R, hR, h⟩ := fredholmD_ne_zero (Real.arctan (1 / 3) / 2) (by linarith) (by linarith)
  have hs : (R * cexp ((-(Real.pi / 2) : ℝ) * I)) ∈ sector (R + 1)
      (thetaMinus (Real.arctan (1 / 3) / 2)) (thetaPlus (Real.arctan (1 / 3) / 2)) :=
    ⟨R, _, hR, by linarith, by unfold thetaMinus; linarith, by unfold thetaPlus; linarith, rfl⟩
  have hk := sector_subset_closedSector (by linarith) _ hs
  refine ⟨_, hk.1, h _ hk ?_⟩
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hR.le]

/-- `n(r, θ₋, θ₊) = O(1)`. -/
theorem resonance_zeroCount_bounded' (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ N : ℕ, ∀ r : ℝ,
      zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε)) ≤ N := by
  obtain ⟨R, hR, h⟩ := fredholmD_ne_zero ε hε hε'
  have hfin := zeroCount_fredholmD_ne_top exists_fredholmD_ne_zero
    (isBounded_sector R (thetaMinus ε) (thetaPlus ε))
    fun h0 => by simpa using norm_pos_of_mem_sector h0
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hfin
  refine ⟨N, fun r => ?_⟩
  rw [hN]
  refine zeroCount_le_of_zeros fun z hz hz0 => ?_
  have hlt : ‖z‖ < R := by
    by_contra hge
    exact h z (sector_subset_closedSector hε' r hz) (not_lt.1 hge) hz0
  obtain ⟨t, θ, ht, -, h1, h2, rfl⟩ := hz
  refine ⟨t, θ, ht, ?_, h1, h2, rfl⟩
  simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos ht] using hlt

end Froese
