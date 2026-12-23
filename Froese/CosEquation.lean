module

public import Froese.Potential
public import Froese.ZeroCount

/-!
# The equation `cos(2z + γ) = ± i A₀⁻¹ e^{-z}`

Formula (2.3) of the manuscript. In the variable `z = -k²/5` the zeros of `Φ_V` are the zeros of
`G(z) = 1 + A₀² e^{2z} cos²(2z + γ)`. For large `Re z` they are simple, and there are exactly two
of them near each point `z_n = (π(n + 1/2) - γ)/2`. Instead of Rouché's theorem we use the inverse
function theorem for `w ↦ e^w sin 2w` at `w = 0`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace Froese

/-- `G(z) = 1 + A₀² e^{2z} cos²(2z + γ)`. -/
def cosG (z : ℂ) : ℂ := 1 + ampA ^ 2 * cexp (2 * z) * Complex.cos (2 * z + gam) ^ 2

/-- The zeros `z_n` of `cos(2z + γ)`. -/
def cosZ (n : ℤ) : ℝ := (Real.pi * (n + 1 / 2) - gam) / 2

theorem Phi_pot (k : ℂ) : Phi pot k = cosG (-k ^ 2 / 5) := by
  have h1 : fourierC pot (2 * k) =
      ampA * cexp (-k ^ 2 / 5) * Complex.cos (2 * (-k ^ 2 / 5) + gam) := by
    rw [fourierC_pot, ← Complex.cos_neg (2 * (-k ^ 2 / 5) + gam)]
    ring_nf
  have h2 : cexp (2 * (-k ^ 2 / 5)) = cexp (-k ^ 2 / 5) ^ 2 := by
    rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
  rw [Phi, neg_mul, fourierC_pot_neg, h1, cosG, h2]
  ring

theorem differentiable_cosG : Differentiable ℂ cosG := by unfold cosG; fun_prop

theorem differentiable_Phi : Differentiable ℂ (Phi pot) := by
  rw [show Phi pot = fun k => cosG (-k ^ 2 / 5) from funext Phi_pot]
  exact differentiable_cosG.comp (by fun_prop)

/-! ### The local equation -/

/-- `h(w) = e^w sin 2w`. -/
def locH (w : ℂ) : ℂ := cexp w * Complex.sin (2 * w)

theorem cosG_shift (n : ℤ) (w : ℂ) :
    cosG (cosZ n + w) = 1 + ampA ^ 2 * Real.exp (2 * cosZ n) * locH w ^ 2 := by
  have h1 : 2 * ((cosZ n : ℂ) + w) + gam = 2 * w + n * Real.pi + Real.pi / 2 := by
    rw [cosZ]; push_cast; ring
  have h2 : Complex.cos (2 * ((cosZ n : ℂ) + w) + gam) ^ 2 = Complex.sin (2 * w) ^ 2 := by
    have h4 := Complex.sin_sq_add_cos_sq (n * Real.pi)
    rw [Complex.sin_int_mul_pi] at h4
    rw [h1, Complex.cos_add_pi_div_two, Complex.sin_add, Complex.sin_int_mul_pi]
    linear_combination Complex.sin (2 * w) ^ 2 * h4
  have h3 : cexp (2 * ((cosZ n : ℂ) + w)) = Real.exp (2 * cosZ n) * cexp w ^ 2 := by
    rw [← Complex.exp_natCast_mul, ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
  rw [cosG, h2, h3, locH]
  ring

theorem hasStrictDerivAt_locH (w : ℂ) : HasStrictDerivAt locH
    (cexp w * Complex.sin (2 * w) + cexp w * (Complex.cos (2 * w) * 2)) w := by
  have h1 : HasStrictDerivAt (fun w : ℂ => 2 * w) 2 w := by
    simpa using (hasStrictDerivAt_id w).const_mul 2
  exact (Complex.hasStrictDerivAt_exp w).mul h1.csin

/-- `|w| ≤ |sin 2w|` for `|Re w| ≤ π/4`. -/
theorem norm_le_norm_sin {w : ℂ} (h : |w.re| ≤ Real.pi / 4) : ‖w‖ ≤ ‖Complex.sin (2 * w)‖ := by
  have hsin : Complex.sin (2 * w) = (Real.sin (2 * w.re) * Real.cosh (2 * w.im) : ℝ) +
      (Real.cos (2 * w.re) * Real.sinh (2 * w.im) : ℝ) * I := by
    have : 2 * w = (2 * w.re : ℝ) + (2 * w.im : ℝ) * I := by
      apply Complex.ext <;> simp
    rw [this, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I]
    push_cast; ring
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, hsin,
    Complex.normSq_add_mul_I, Complex.normSq_apply]
  have hpi := Real.pi_pos
  have h1 : 2 / Real.pi * |2 * w.re| ≤ |Real.sin (2 * w.re)| :=
    Real.mul_abs_le_abs_sin (by rw [abs_mul, abs_two]; linarith)
  have h2 : |w.re| ≤ |Real.sin (2 * w.re)| := by
    refine le_trans ?_ h1
    rw [abs_mul, abs_two, div_mul_eq_mul_div, le_div_iff₀ hpi]
    nlinarith [abs_nonneg w.re, Real.pi_lt_four]
  have h3 : w.re ^ 2 ≤ Real.sin (2 * w.re) ^ 2 := sq_le_sq.2 h2
  have h4 : |2 * w.im| ≤ |Real.sinh (2 * w.im)| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have h5 : (2 * w.im) ^ 2 ≤ Real.sinh (2 * w.im) ^ 2 := sq_le_sq.2 h4
  have h6 := Real.cosh_sq (2 * w.im)
  have h7 := Real.sin_sq_add_cos_sq (2 * w.re)
  have e : (Real.sin (2 * w.re) * Real.cosh (2 * w.im)) ^ 2 +
      (Real.cos (2 * w.re) * Real.sinh (2 * w.im)) ^ 2 =
      Real.sin (2 * w.re) ^ 2 + Real.sinh (2 * w.im) ^ 2 := by
    rw [mul_pow, mul_pow, h6]
    linear_combination Real.sinh (2 * w.im) ^ 2 * h7
  rw [e]
  nlinarith [sq_nonneg w.im]

/-- The local inverse of `h` at zero. -/
theorem locH_local : ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 10 ∧ 0 < δ ∧
    InjOn locH (Metric.ball 0 ρ) ∧ (∀ q : ℂ, ‖q‖ < δ → ∃ w ∈ Metric.ball (0 : ℂ) ρ, locH w = q) ∧
    ∀ w ∈ Metric.ball (0 : ℂ) ρ, deriv locH w ≠ 0 := by
  have hd := hasStrictDerivAt_locH 0
  have hd0 : cexp 0 * Complex.sin (2 * 0) + cexp 0 * (Complex.cos (2 * 0) * 2) = 2 := by simp
  rw [hd0] at hd
  have hF := hd.hasStrictFDerivAt_equiv two_ne_zero
  have hinj : InjOn locH (hF.toOpenPartialHomeomorph locH).source := by
    have := (hF.toOpenPartialHomeomorph locH).injOn
    simpa using this
  have hsrc : (hF.toOpenPartialHomeomorph locH).source ∈ 𝓝 (0 : ℂ) :=
    (hF.toOpenPartialHomeomorph locH).open_source.mem_nhds
      hF.mem_toOpenPartialHomeomorph_source
  have hder : ∀ᶠ w in 𝓝 (0 : ℂ), deriv locH w ≠ 0 := by
    have : deriv locH = fun w =>
        cexp w * Complex.sin (2 * w) + cexp w * (Complex.cos (2 * w) * 2) :=
      funext fun w => (hasStrictDerivAt_locH w).hasDerivAt.deriv
    rw [this]
    exact (by fun_prop : ContinuousAt (fun w : ℂ => cexp w * Complex.sin (2 * w) +
      cexp w * (Complex.cos (2 * w) * 2)) 0).eventually_ne (by simp)
  obtain ⟨ρ₁, h1, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem hsrc hder)
  set ρ := min ρ₁ (1 / 10)
  have hρ : 0 < ρ := lt_min h1 (by norm_num)
  have hsub : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 ρ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hmap := hd.map_nhds_eq two_ne_zero
  have h0 : locH 0 = 0 := by simp [locH]
  rw [h0] at hmap
  have himg : locH '' Metric.ball 0 ρ ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]; exact image_mem_map (Metric.ball_mem_nhds _ hρ)
  obtain ⟨δ, h3, h4⟩ := Metric.mem_nhds_iff.1 himg
  exact ⟨ρ, δ, hρ, min_le_right _ _, h3, hinj.mono fun w hw => (h2 (hsub hw)).1,
    fun q hq => h4 (by simpa using hq), fun w hw => (h2 (hsub hw)).2⟩

end Froese
