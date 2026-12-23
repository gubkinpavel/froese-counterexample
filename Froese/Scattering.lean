module

public import Froese.FredholmSeries

/-!
# The scattering relation

Let `m = jost λ` and `n(x) = jost (-λ) (-x)`. The functions `e^{λx} m(x)` and `e^{λx} n(x)` are the
Jost solutions with the behaviour `e^{λx}` at `+∞` and at `-∞`. We prove

`n(x) = D(-k) m(x) + β e^{-2λx} jost (-λ) x`, `β = -(1/(2λ)) ∫ e^{2λy} V n dy`,

from the integral equations, and deduce `D(k) D(-k) = 1 - β²`. This replaces formula (3.2) of the
manuscript, which is derived there from the theory of trace class operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

/-- `n(x)`, where `e^{λx} n(x)` is the Jost solution at `-∞` that behaves as `e^{λx}`. -/
def jostL (l : ℂ) (x : ℝ) : ℂ := jost (-l) (-x)

theorem jostL_bound (l : ℂ) (x : ℝ) : ‖jostL l x‖ ≤
    2 * jostK (2 * ‖l‖ + 1) * Real.exp ((2 * ‖l‖ + 1) * |x|) := by
  simpa [jostL] using jost_bound (l := -l) (b := 2 * ‖l‖ + 1) (by simp) (-x)

theorem continuous_jostL {l : ℂ} (hl : l ≠ 0) : Continuous (jostL l) :=
  (continuous_jost (neg_ne_zero.2 hl)).comp continuous_neg

/-- `D(-k)` in terms of `n`. -/
def detM (l : ℂ) : ℂ := 1 + 1 / (2 * l) * ∫ y, (pot y : ℂ) * jostL l y

/-- `B̃ = D(-k) B(k)`. -/
def ampB (l : ℂ) : ℂ := ∫ y : ℝ, cexp (2 * l * y) * ((pot y : ℂ) * jostL l y)

theorem integral_neg_pot (f : ℝ → ℂ) :
    ∫ y, (pot y : ℂ) * f (-y) = ∫ y, (pot y : ℂ) * f y := by
  rw [← integral_neg_eq_self]
  simp [pot_neg]

theorem fredholmD_neg {k : ℂ} (hk : k ≠ 0) : fredholmD pot (-k) = detM (I * k) := by
  rw [fredholmD_eq_jost (neg_ne_zero.2 hk), detM, ← integral_neg_pot]
  simp only [jostL, mul_neg]
  field_simp
  ring

/-- The equation for `n`, with the integrals over the half-lines separated. -/
theorem jostL_eq {l : ℂ} (hl : l ≠ 0) (x : ℝ) :
    jostL l x = detM l - 1 / (2 * l) *
      (cexp (-(2 * l) * x) * (∫ y in Iic x, cexp (2 * l * y) * ((pot y : ℂ) * jostL l y)) +
        ∫ y in Ioi x, (pot y : ℂ) * jostL l y) := by
  have hl' : -l ≠ 0 := neg_ne_zero.2 hl
  have h2 := integrable_pot_mul (continuous_jostL hl) (jostL_bound l)
  have e1 : ∫ y in Ioi (-x), cexp (2 * -l * y) * ((pot y : ℂ) * jost (-l) y) =
      ∫ y in Iic x, cexp (2 * l * y) * ((pot y : ℂ) * jostL l y) := by
    rw [← integral_comp_neg_Iic]
    refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
    simp [pot_neg, jostL]
  have e2 : ∫ y in Ioi (-x), (pot y : ℂ) * jost (-l) y =
      ∫ y in Iic x, (pot y : ℂ) * jostL l y := by
    rw [← integral_comp_neg_Iic]
    refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
    simp [pot_neg, jostL]
  have e3 := intervalIntegral.integral_Iic_add_Ioi (b := x) h2.integrableOn h2.integrableOn
  rw [jostL, jost_eq hl', volt_eq (-l) (continuous_jost hl') (jost_bound le_rfl), e1, e2, detM,
    ← e3]
  have : cexp (-(2 * -l) * ((-x : ℝ) : ℂ)) = cexp (-(2 * l) * x) := by push_cast; ring_nf
  rw [this]
  field_simp
  ring

theorem kap_neg (l : ℂ) (s : ℝ) : kap l s * cexp (-(2 * l) * s) = kap (-l) s := by
  have : cexp (2 * l * s) * cexp (-(2 * l) * s) = 1 := by rw [← Complex.exp_add]; simp
  rw [kap, kap, div_mul_eq_mul_div, sub_mul, this, mul_neg, div_neg, ← neg_div]
  ring

/-- `n = D(-k) m + β e^{-2λx} jost (-λ)`. -/
theorem jostL_eq_combination {l : ℂ} (hl : l ≠ 0) (x : ℝ) :
    detM l * jost l x =
      jostL l x - -(ampB l / (2 * l)) * (cexp (-(2 * l) * x) * jost (-l) x) := by
  have hl' : -l ≠ 0 := neg_ne_zero.2 hl
  set b := 2 * ‖l‖ + 1 with hb
  set β := -(ampB l / (2 * l)) with hβ
  have hcn := continuous_jostL hl
  have hcm := continuous_jost hl'
  have hK := (jostK_pos b).le
  have hbn : ∀ y, ‖jostL l y‖ ≤ 2 * jostK b * Real.exp (b * |y|) := jostL_bound l
  have hbm : ∀ y, ‖jost (-l) y‖ ≤ 2 * jostK b * Real.exp (b * |y|) := fun y =>
    jost_bound (by simp [hb]) y
  have hbe : ∀ y : ℝ, ‖β * (cexp (-(2 * l) * y) * jost (-l) y)‖ ≤
      (‖β‖ * (2 * jostK b)) * Real.exp ((‖-(2 * l)‖ + b) * |y|) := by
    intro y
    rw [norm_mul, norm_mul, add_mul, Real.exp_add]
    calc _ ≤ ‖β‖ * (Real.exp (‖-(2 * l)‖ * |y|) * (2 * jostK b * Real.exp (b * |y|))) := by
          gcongr
          · exact norm_cexp_mul_le _ _
          · exact hbm y
      _ = _ := by ring
  have hbd : ∀ y : ℝ, ‖jostL l y - β * (cexp (-(2 * l) * y) * jost (-l) y)‖ ≤
      (2 * jostK b + ‖β‖ * (2 * jostK b)) * Real.exp ((‖-(2 * l)‖ + b) * |y|) := by
    intro y
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((hbn y).trans ?_) (hbe y)
    have : 0 ≤ ‖-(2 * l)‖ := norm_nonneg _
    gcongr
    linarith
  symm
  refine eq_mul_jost hl (by fun_prop) hbd (fun x => ?_) x
  rw [volt_sub l hcn (by fun_prop) hbn hbe, volt_const_mul]
  have h1 : volt l (fun y : ℝ => cexp (-(2 * l) * y) * jost (-l) y) x =
      cexp (-(2 * l) * x) * (jost (-l) x - 1) := by
    have : jost (-l) x - 1 = volt (-l) (jost (-l)) x := by rw [jost_eq hl' x]; ring
    rw [this, volt, volt, ← integral_const_mul]
    congr 1; ext y
    rw [← kap_neg]
    have : cexp (-(2 * l) * y) = cexp (-(2 * l) * x) * cexp (-(2 * l) * ((y - x : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; ring
  have hi := integrable_pot_exp_mul (2 * l) hcn hbn
  have e3 := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
  rw [h1, volt_eq l hcn hbn]
  nth_rw 1 [jostL_eq hl x]
  rw [hβ, ampB, ← e3]
  field_simp
  ring

/-- `D(k) D(-k) = 1 - β²`, the replacement of formula (3.2). -/
theorem fredholmD_mul_neg {k : ℂ} (hk : k ≠ 0) :
    fredholmD pot k * detM (I * k) = 1 - (ampB (I * k) / (2 * (I * k))) ^ 2 := by
  set l := I * k with hl'
  have hl : l ≠ 0 := mul_ne_zero I_ne_zero hk
  have hln : -l ≠ 0 := neg_ne_zero.2 hl
  have hcm := continuous_jost hln
  have hbm : ∀ y, ‖jost (-l) y‖ ≤ 2 * jostK (2 * ‖l‖ + 1) * Real.exp ((2 * ‖l‖ + 1) * |y|) :=
    fun y => jost_bound (by simp) y
  have h1 : ∫ y, (pot y : ℂ) * (detM l * jost l y) = (∫ y, (pot y : ℂ) * jostL l y) -
      -(ampB l / (2 * l)) * ampB l := by
    have hB : ampB l = ∫ y : ℝ, cexp (-(2 * l) * y) * ((pot y : ℂ) * jost (-l) y) := by
      rw [ampB, ← integral_neg_eq_self]
      congr 1; ext y
      simp [pot_neg, jostL]
    nth_rw 2 [hB]
    rw [← integral_const_mul, ← integral_sub
      (integrable_pot_mul (continuous_jostL hl) (jostL_bound l))
      ((integrable_pot_exp_mul _ hcm hbm).const_mul _)]
    congr 1; ext y
    rw [jostL_eq_combination hl]
    ring
  have h2 : ∫ y, (pot y : ℂ) * (detM l * jost l y) = detM l * ∫ y, (pot y : ℂ) * jost l y := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  rw [fredholmD_eq_jost hk, ← hl', sub_mul, one_mul, mul_right_comm, mul_assoc, ← h2, h1]
  nth_rw 1 [detM]
  field_simp
  ring

end Froese
