module

public import Froese.Born

/-!
# The quadratic term as a one-dimensional integral

`S(λ) = ∬ e^{2λ min(x,y)} V(x) V(y) dx dy = 2 ∫_0^∞ J(s) ds` with
`J(s) = ∫ e^{2λx} V(x) V(x+s) dx`, and `J` is a sum of four Gaussian integrals.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

/-- `J(s) = ∫ e^{2λx} V(x) V(x+s) dx`. -/
def corrJ (l : ℂ) (s : ℝ) : ℂ :=
  ∫ x : ℝ, cexp (2 * l * x) * ((pot x : ℂ) * (pot (x + s) : ℂ))

theorem abs_pot_mul_shift_le (x s : ℝ) :
    |pot x| * |pot (x + s)| ≤ Real.exp (-(1 / 2) * x ^ 2) * Real.exp (-(1 / 4) * s ^ 2) := by
  calc _ ≤ Real.exp (-x ^ 2) * Real.exp (-(x + s) ^ 2) := by
        gcongr <;> exact abs_pot_le _
    _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [sq_nonneg (3 * x + 2 * s), sq_nonneg s]

theorem integrable_exp_gauss (a : ℝ) :
    Integrable fun x : ℝ => Real.exp (a * |x|) * Real.exp (-(1 / 2) * x ^ 2) := by
  refine ((integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul
    (Real.exp (a ^ 2))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (|x| / 2 - a), sq_abs x]

theorem integrable_double {l : ℂ} (hl : 0 ≤ l.re) : Integrable (fun p : ℝ × ℝ =>
    cexp (2 * l * p.1) * ((pot p.1 : ℂ) *
      (cexp (-(2 * l) * (max (-p.2) 0 : ℝ)) * (pot (p.1 + p.2) : ℂ)))) (volume.prod volume) := by
  have hp := continuous_pot
  refine ((integrable_exp_gauss ‖2 * l‖).mul_prod
    (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num))).mono' (by fun_prop)
    (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := norm_cexp_mul_le (2 * l) p.1
  have h2 := norm_scat_kernel_le_one hl 0 p.2
  rw [zero_sub] at h2
  have h3 := abs_pot_mul_shift_le p.1 p.2
  calc _ ≤ Real.exp (‖2 * l‖ * |p.1|) * (|pot p.1| * (1 * |pot (p.1 + p.2)|)) := by gcongr
    _ = Real.exp (‖2 * l‖ * |p.1|) * (|pot p.1| * |pot (p.1 + p.2)|) := by ring
    _ ≤ Real.exp (‖2 * l‖ * |p.1|) *
        (Real.exp (-(1 / 2) * p.1 ^ 2) * Real.exp (-(1 / 4) * p.2 ^ 2)) := by gcongr
    _ = _ := by ring

theorem integral_even {f : ℝ → ℂ} (hi : Integrable fun s => f |s|) :
    ∫ s, f |s| = 2 * ∫ s in Ioi (0 : ℝ), f s := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn, two_mul]
  have h1 : ∫ s in Ioi (0 : ℝ), f |s| = ∫ s in Ioi (0 : ℝ), f s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs => by
      simp only [abs_of_pos (show 0 < s from hs)]
  have h2 : ∫ s in Iic (0 : ℝ), f |s| = ∫ s in Ioi (0 : ℝ), f |s| := by
    have := integral_comp_neg_Iic (0 : ℝ) fun s => f |s|
    simpa using this
  rw [h2, h1]

theorem bornS_eq {l : ℂ} (hl : 0 ≤ l.re) : bornS l = 2 * ∫ s in Ioi (0 : ℝ), corrJ l s := by
  have h1 : bornS l = ∫ x : ℝ, ∫ s : ℝ, cexp (2 * l * x) * ((pot x : ℂ) *
      (cexp (-(2 * l) * (max (-s) 0 : ℝ)) * (pot (x + s) : ℂ))) := by
    rw [bornS]
    congr 1; ext x
    rw [integral_const_mul, integral_const_mul, scatT]
    congr 2
    rw [← integral_add_left_eq_self _ x]
    congr 1; ext s
    rw [show x - (x + s) = -s by ring, mul_one]
  have h2 : ∀ s : ℝ, ∫ x : ℝ, cexp (2 * l * x) * ((pot x : ℂ) *
      (cexp (-(2 * l) * (max (-s) 0 : ℝ)) * (pot (x + s) : ℂ))) = corrJ l |s| := by
    intro s
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs, corrJ, max_eq_right (by linarith)]
      simp
    · rw [abs_of_nonpos hs, corrJ, max_eq_left (by linarith),
        ← integral_sub_right_eq_self (fun x : ℝ => cexp (2 * l * x) * ((pot x : ℂ) *
          (cexp (-(2 * l) * ((-s : ℝ) : ℂ)) * (pot (x + s) : ℂ)))) s]
      congr 1; ext x
      have : cexp (2 * l * x) =
          cexp (2 * l * ((x - s : ℝ) : ℂ)) * cexp (-(2 * l) * ((-s : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      rw [this, sub_add_cancel, ← sub_eq_add_neg]
      ring
  have hi := (integrable_double hl).integral_prod_right
  simp only [h2] at hi
  rw [h1, integral_integral_swap (integrable_double hl)]
  simp only [h2]
  exact integral_even hi

/-- The Gaussian integral `∫ e^{2λx - p x² - q (x+s)²} dx`. -/
def gaussJ (l p q : ℂ) (s : ℝ) : ℂ :=
  (Real.pi / (p + q)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (p + q)) *
    cexp (-(p * q / (p + q)) * s ^ 2 + -(2 * q / (p + q) * l) * s)

theorem hasIntegral_gaussJ {p q : ℂ} (h : 0 < (p + q).re) (l : ℂ) (s : ℝ) :
    (Integrable fun x : ℝ => cexp (2 * l * x) * (cexp (-p * x ^ 2) * cexp (-q * (x + s) ^ 2))) ∧
    ∫ x : ℝ, cexp (2 * l * x) * (cexp (-p * x ^ 2) * cexp (-q * (x + s) ^ 2)) = gaussJ l p q s := by
  have hb : (-(p + q)).re < 0 := by rw [neg_re]; linarith
  have h0 : p + q ≠ 0 := fun h' => by simp [h'] at h
  have e : (fun x : ℝ => cexp (2 * l * x) * (cexp (-p * x ^ 2) * cexp (-q * (x + s) ^ 2))) =
      fun x : ℝ => cexp (-(p + q) * x ^ 2 + (2 * l - 2 * q * s) * x + -q * s ^ 2) := by
    ext x
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  rw [e]
  refine ⟨integrable_cexp_quadratic' hb _ _, ?_⟩
  rw [integral_cexp_quadratic hb, neg_neg, gaussJ, mul_assoc ((Real.pi / (p + q) : ℂ) ^ (1 / 2 : ℂ)),
    ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- `c̄`. -/
def cb : ℂ := starRingEnd ℂ cc

theorem cc_re : cc.re = 1 := by simp [cc]
theorem cb_eq : cb = 1 - 2 * I := conj_cc
theorem cb_re : cb.re = 1 := by simp [cb_eq]

theorem corrJ_eq (l : ℂ) (s : ℝ) : corrJ l s =
    (gaussJ l cc cc s + gaussJ l cc cb s + gaussJ l cb cc s + gaussJ l cb cb s) / 4 := by
  have hs : ∀ {p q : ℂ}, p.re = 1 → q.re = 1 → 0 < (p + q).re := fun hp hq => by
    rw [add_re, hp, hq]; norm_num
  obtain ⟨i1, e1⟩ := hasIntegral_gaussJ (hs cc_re cc_re) l s
  obtain ⟨i2, e2⟩ := hasIntegral_gaussJ (hs cc_re cb_re) l s
  obtain ⟨i3, e3⟩ := hasIntegral_gaussJ (hs cb_re cc_re) l s
  obtain ⟨i4, e4⟩ := hasIntegral_gaussJ (hs cb_re cb_re) l s
  rw [← e1, ← e2, ← e3, ← e4, ← integral_add' i1 i2, ← integral_add' (i1.add i2) i3,
    ← integral_add' ((i1.add i2).add i3) i4, ← integral_div, corrJ]
  congr 1; ext x
  rw [pot_eq, pot_eq, ← cb]
  simp only [Pi.add_apply]
  push_cast
  ring

end Froese
