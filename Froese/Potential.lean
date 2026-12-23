module

public import Froese.Conjecture

/-!
# The potential

Elementary properties of `pot`: Gaussian bound, evenness, integrability against exponentials, and
formula (2.2) for its Fourier transform.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

theorem pot_neg (x : ℝ) : pot (-x) = pot x := by simp [pot]

theorem continuous_pot : Continuous pot := by unfold pot; fun_prop

theorem abs_pot_le (x : ℝ) : |pot x| ≤ Real.exp (-x ^ 2) := by
  rw [pot, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- The constant `M_b` with `|V(x)| e^{b|x|} ≤ M_b / (1 + x²)`. -/
def potM (b : ℝ) : ℝ := 2 * Real.exp (b ^ 2)

theorem potM_pos (b : ℝ) : 0 < potM b := by unfold potM; positivity

theorem potM_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : potM a ≤ potM b := by
  unfold potM
  gcongr

theorem pot_mul_exp_le (b x : ℝ) : |pot x| * Real.exp (b * |x|) ≤ potM b * (1 + x ^ 2)⁻¹ := by
  have h1 : 1 + x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by
    have := Real.add_one_le_exp (x ^ 2 / 2)
    nlinarith [sq_nonneg x]
  have h2 : |pot x| * Real.exp (b * |x|) ≤ Real.exp (b ^ 2) * Real.exp (-(x ^ 2 / 2)) := by
    refine (mul_le_mul_of_nonneg_right (abs_pot_le x) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg (|x| - b), sq_abs x, sq_nonneg b, sq_nonneg |x|]
  refine h2.trans ?_
  rw [potM, mul_comm 2, mul_assoc]
  gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

theorem integrable_pot_exp (b : ℝ) : Integrable fun x : ℝ => |pot x| * Real.exp (b * |x|) := by
  refine (integrable_inv_one_add_sq.const_mul (potM b)).mono'
    (by have := continuous_pot; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pot_mul_exp_le b x

/-- `V · f` is integrable for every continuous `f` of exponential growth. -/
theorem integrable_pot_mul {f : ℝ → ℂ} (hf : Continuous f) {C b : ℝ}
    (h : ∀ x, ‖f x‖ ≤ C * Real.exp (b * |x|)) : Integrable fun x : ℝ => (pot x : ℂ) * f x := by
  refine ((integrable_pot_exp b).const_mul C).mono'
    (by have := continuous_pot; fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  calc |pot x| * ‖f x‖ ≤ |pot x| * (C * Real.exp (b * |x|)) := by gcongr; exact h x
    _ = _ := by ring

theorem integrable_pot : Integrable pot := by
  refine ((integrable_pot_exp 0).mono' continuous_pot.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_))
  simp

/-- `c = 1 + 2i`. -/
def cc : ℂ := 1 + 2 * I

theorem conj_cc : starRingEnd ℂ cc = 1 - 2 * I := by
  apply Complex.ext <;> simp [cc]

theorem pot_eq (x : ℝ) :
    (pot x : ℂ) = (cexp (-cc * x ^ 2) + cexp (-(starRingEnd ℂ cc) * x ^ 2)) / 2 := by
  have h1 : -cc * (x : ℂ) ^ 2 = -(x : ℂ) ^ 2 + (-(2 * (x : ℂ) ^ 2)) * I := by unfold cc; ring
  have h2 : -(starRingEnd ℂ cc) * (x : ℂ) ^ 2 = -(x : ℂ) ^ 2 + (2 * (x : ℂ) ^ 2) * I := by
    rw [conj_cc]; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, pot]
  push_cast
  rw [Complex.cos]
  ring_nf

/-- The square root `√(π/c)`. -/
def rootc : ℂ := (Real.pi / cc) ^ (1 / 2 : ℂ)

/-- The amplitude `A₀` in (2.2). -/
def ampA : ℝ := ‖rootc‖

/-- The phase `γ` in (2.2). -/
def gam : ℝ := -arg rootc

theorem cc_ne_zero : cc ≠ 0 := by
  intro h; have := congrArg re h; simp [cc] at this

theorem rootc_ne_zero : rootc ≠ 0 := by
  simp [rootc, Complex.cpow_eq_zero_iff, cc_ne_zero, Real.pi_ne_zero]

theorem ampA_pos : 0 < ampA := norm_pos_iff.2 rootc_ne_zero

theorem rootc_eq : rootc = ampA * cexp (-(gam * I)) := by
  rw [ampA, gam]
  simp

theorem conj_rootc : starRingEnd ℂ rootc = (Real.pi / starRingEnd ℂ cc) ^ (1 / 2 : ℂ) := by
  have h : arg (Real.pi / cc) ≠ Real.pi := by
    intro h
    have := (Complex.arg_eq_pi_iff.1 h).1
    simp [cc, div_re, normSq_apply] at this
    nlinarith [Real.pi_pos]
  have h2 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by apply Complex.ext <;> simp
  have h3 := Complex.conj_cpow (Real.pi / cc) (1 / 2) h
  rw [h2, map_div₀, conj_ofReal] at h3
  exact h3.symm

theorem inv_cc : cc⁻¹ = (1 - 2 * I) / 5 := by
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
  unfold cc; ring_nf; simp; norm_num

theorem inv_conj_cc : (starRingEnd ℂ cc)⁻¹ = (1 + 2 * I) / 5 := by
  rw [← map_inv₀, inv_cc, map_div₀, map_sub, map_mul, conj_I, map_one, map_ofNat, map_ofNat]
  ring

theorem fourier_gauss {b : ℂ} (hb : 0 < b.re) (ζ : ℂ) :
    ∫ x : ℝ, cexp (-I * ζ * x) * cexp (-b * x ^ 2) =
      (Real.pi / b) ^ (1 / 2 : ℂ) * cexp (-ζ ^ 2 / 4 * b⁻¹) := by
  have := integral_cexp_quadratic (b := -b) (by simpa using hb) (-I * ζ) 0
  convert this using 2
  · ext x; rw [← Complex.exp_add]; ring_nf
  · simp
  · have : b ≠ 0 := fun h => by simp [h] at hb
    congr 1
    field_simp
    simp

theorem integrable_fourier_gauss {b : ℂ} (hb : 0 < b.re) (ζ : ℂ) :
    Integrable fun x : ℝ => cexp (-I * ζ * x) * cexp (-b * x ^ 2) := by
  have := GaussianFourier.integrable_cexp_neg_mul_sq_add_real_mul_I (b := b) hb 0
  have := integrable_cexp_quadratic' (b := -b) (by simpa using hb) (-I * ζ) 0
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Complex.exp_add]; ring_nf

/-- Formula (2.2). -/
theorem fourierC_pot (ζ : ℂ) :
    fourierC pot ζ = ampA * cexp (-ζ ^ 2 / 20) * Complex.cos (ζ ^ 2 / 10 - gam) := by
  have h1 : 0 < cc.re := by simp [cc]
  have h2 : 0 < (starRingEnd ℂ cc).re := by simp [cc]
  have : fourierC pot ζ = ∫ x : ℝ, (cexp (-I * ζ * x) * cexp (-cc * x ^ 2) +
      cexp (-I * ζ * x) * cexp (-(starRingEnd ℂ cc) * x ^ 2)) / 2 := by
    unfold fourierC
    congr 1; ext x; rw [pot_eq]; ring
  rw [this, integral_div, integral_add (integrable_fourier_gauss h1 ζ)
    (integrable_fourier_gauss h2 ζ), fourier_gauss h1, fourier_gauss h2, ← conj_rootc, ← rootc,
    rootc_eq, inv_cc, inv_conj_cc, Complex.cos]
  have e1 : cexp (-ζ ^ 2 / 4 * ((1 - 2 * I) / 5)) =
      cexp (-ζ ^ 2 / 20) * cexp (ζ ^ 2 / 10 * I) := by rw [← Complex.exp_add]; ring_nf
  have e2 : cexp (-ζ ^ 2 / 4 * ((1 + 2 * I) / 5)) =
      cexp (-ζ ^ 2 / 20) * cexp (-(ζ ^ 2 / 10 * I)) := by rw [← Complex.exp_add]; ring_nf
  have e3 : cexp ((ζ ^ 2 / 10 - gam) * I) = cexp (ζ ^ 2 / 10 * I) * cexp (-(gam * I)) := by
    rw [← Complex.exp_add]; ring_nf
  have e4 : cexp (-(ζ ^ 2 / 10 - gam) * I) = cexp (-(ζ ^ 2 / 10 * I)) * cexp (gam * I) := by
    rw [← Complex.exp_add]; ring_nf
  have e5 : starRingEnd ℂ (ampA * cexp (-(gam * I))) = ampA * cexp (gam * I) := by
    rw [map_mul, conj_ofReal, ← Complex.exp_conj]; simp
  rw [e1, e2, e3, e4, e5]
  ring

theorem fourierC_pot_neg (ζ : ℂ) : fourierC pot (-ζ) = fourierC pot ζ := by
  simp [fourierC_pot]

theorem differentiable_fourierC_pot : Differentiable ℂ (fourierC pot) := by
  rw [show fourierC pot = _ from funext fourierC_pot]
  fun_prop

end Froese
