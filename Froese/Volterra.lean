module

public import Froese.Potential

/-!
# The Volterra operator of the Jost equation

For `λ ≠ 0` the functions `e^{λx} m(x)` solving `f'' = (V + λ²) f` with `m → 1` at `+∞` are the
solutions of `m = 1 + volt λ m`, where

`volt λ f x = ∫_x^∞ (e^{2λ(y-x)} - 1) / (2λ) · V(y) f(y) dy`.

In the norm with weight `e^{b|x|} e^{-N arctan x}` the operator `volt λ` has norm `O(1/N)`, locally
uniformly in `λ`. This gives uniqueness and the convergence of the iterates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

/-- The Volterra kernel `(e^{2λs} - 1) / (2λ)`. -/
def kap (l : ℂ) (s : ℝ) : ℂ := (cexp (2 * l * s) - 1) / (2 * l)

/-- The Volterra operator. -/
def volt (l : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in Ioi x, kap l (y - x) * ((pot y : ℂ) * f y)

theorem norm_kap_le (l : ℂ) (s : ℝ) : ‖kap l s‖ ≤ |s| * Real.exp (2 * ‖l‖ * |s|) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [kap]
  have h := norm_exp_sub_sum_le_norm_mul_exp (2 * l * s) 1
  have h2 : ‖2 * l * (s : ℂ)‖ = 2 * ‖l‖ * |s| := by simp
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, h2] at h
  have h3 : 0 < ‖2 * l‖ := norm_pos_iff.2 (by simpa using hl)
  rw [kap, norm_div, div_le_iff₀ h3]
  refine h.trans (le_of_eq ?_)
  rw [norm_mul, norm_ofNat]; ring

theorem norm_kap_le_exp {l : ℂ} {b : ℝ} (hb : 2 * ‖l‖ + 1 ≤ b) (x y : ℝ) :
    ‖kap l (y - x)‖ ≤ Real.exp (b * |x|) * Real.exp (b * |y|) := by
  refine (norm_kap_le l _).trans ?_
  have h1 : |y - x| ≤ Real.exp |y - x| := by linarith [Real.add_one_le_exp |y - x|]
  calc |y - x| * Real.exp (2 * ‖l‖ * |y - x|)
      ≤ Real.exp |y - x| * Real.exp (2 * ‖l‖ * |y - x|) := by gcongr
    _ = Real.exp ((2 * ‖l‖ + 1) * |y - x|) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (b * (|y| + |x|)) := by
        have := abs_sub y x
        have h0 : (0:ℝ) ≤ 2 * ‖l‖ + 1 := by positivity
        have := h0.trans hb
        gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

@[fun_prop]
theorem continuous_kap (l : ℂ) : Continuous (kap l) := by unfold kap; fun_prop

/-! ### Weighted bound -/

/-- The weight `e^{-N arctan x}`. -/
def wt (N x : ℝ) : ℝ := Real.exp (-N * Real.arctan x)

theorem wt_pos (N x : ℝ) : 0 < wt N x := Real.exp_pos _

theorem wt_le {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : wt N x ≤ Real.exp (N * 2) := by
  apply Real.exp_le_exp.2
  nlinarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four]

theorem one_le_wt {N : ℝ} (hN : 0 ≤ N) (x : ℝ) : 1 ≤ Real.exp (N * 2) * wt N x := by
  rw [wt, ← Real.exp_add]
  apply Real.one_le_exp
  nlinarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]

theorem continuous_wt (N : ℝ) : Continuous (wt N) := by
  unfold wt; exact Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan)

theorem integrable_wt {N : ℝ} (hN : 0 ≤ N) :
    Integrable fun y : ℝ => wt N y * (1 + y ^ 2)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul (Real.exp (N * 2))).mono'
    ((continuous_wt N).mul (Continuous.inv₀ (by fun_prop) fun y => by positivity)
      ).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _ _).le (by positivity))]
  gcongr
  exact wt_le hN y

theorem integral_wt_le {N : ℝ} (hN : 0 < N) (x : ℝ) :
    ∫ y in Ioi x, wt N y * (1 + y ^ 2)⁻¹ ≤ wt N x / N := by
  have hd : ∀ y ∈ Ici x, HasDerivAt (fun y => -(wt N y / N)) (wt N y * (1 + y ^ 2)⁻¹) y := by
    intro y _
    have := (((Real.hasDerivAt_arctan y).const_mul (-N)).exp.div_const N).neg
    refine this.congr_deriv ?_
    simp only [wt]; field_simp
  have ht : Tendsto (fun y => -(wt N y / N)) atTop
      (𝓝 (-(Real.exp (-N * (Real.pi / 2)) / N))) := by
    have : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    exact (((Real.continuous_exp.tendsto _).comp (this.const_mul (-N))).div_const N).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_wt hN.le).integrableOn ht]
  have : 0 < Real.exp (-N * (Real.pi / 2)) / N := by positivity
  linarith

theorem volt_bound {l : ℂ} {b N C : ℝ}
    (hk : ∀ x y, x < y → ‖kap l (y - x)‖ ≤ Real.exp (b * |x|) * Real.exp (b * |y|))
    (hN : 0 < N) {f : ℝ → ℂ}
    (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (b * |y|) * wt N y) (x : ℝ) :
    ‖volt l f x‖ ≤ C * potM (2 * b) / N * Real.exp (b * |x|) * wt N x := by
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hf 0)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (mul_pos (Real.exp_pos _) (wt_pos _ _))
  have hint := ((integrable_wt hN.le).const_mul
    (C * potM (2 * b) * Real.exp (b * |x|))).integrableOn (s := Ioi x)
  refine (norm_integral_le_of_norm_le hint
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)).trans ?_
  · rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    calc ‖kap l (y - x)‖ * (|pot y| * ‖f y‖)
        ≤ (Real.exp (b * |x|) * Real.exp (b * |y|)) *
          (|pot y| * (C * Real.exp (b * |y|) * wt N y)) := by
          gcongr
          · exact hk x y hy
          · exact hf y
      _ = C * Real.exp (b * |x|) * wt N y * (|pot y| * Real.exp (2 * b * |y|)) := by
          rw [show 2 * b * |y| = b * |y| + b * |y| by ring, Real.exp_add]; ring
      _ ≤ C * Real.exp (b * |x|) * wt N y * (potM (2 * b) * (1 + y ^ 2)⁻¹) := by
          have := (wt_pos N y).le
          exact mul_le_mul_of_nonneg_left (pot_mul_exp_le _ _) (by positivity)
      _ = _ := by ring
  · rw [integral_const_mul]
    calc C * potM (2 * b) * Real.exp (b * |x|) * ∫ y in Ioi x, wt N y * (1 + y ^ 2)⁻¹
        ≤ C * potM (2 * b) * Real.exp (b * |x|) * (wt N x / N) := by
          have := (potM_pos (2 * b)).le
          gcongr
          exact integral_wt_le hN x
      _ = _ := by ring

/-- Uniqueness for the Volterra equation in the class of functions of exponential growth. -/
theorem volt_unique {l : ℂ} {f : ℝ → ℂ} {C a : ℝ} (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (a * |y|))
    (h : ∀ x, f x = volt l f x) (x : ℝ) : f x = 0 := by
  set b := max a (2 * ‖l‖ + 1)
  have hb : 2 * ‖l‖ + 1 ≤ b := le_max_right _ _
  set N := 2 * potM (2 * b)
  have hM := potM_pos (2 * b)
  have hN : 0 < N := by positivity
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf 0)
  have key : ∀ n : ℕ, ∀ y, ‖f y‖ ≤ C * Real.exp (N * 2) * (1 / 2) ^ n * Real.exp (b * |y|) *
      wt N y := by
    intro n
    induction n with
    | zero =>
      intro y
      have h1 := one_le_wt hN.le y
      calc ‖f y‖ ≤ C * Real.exp (a * |y|) * 1 := by simpa using hf y
        _ ≤ C * Real.exp (b * |y|) * (Real.exp (N * 2) * wt N y) := by
            have : a ≤ b := le_max_left _ _
            gcongr
        _ = _ := by ring
    | succ n ih =>
      intro y
      rw [h y]
      refine (volt_bound (fun x y _ => norm_kap_le_exp hb x y) hN ih y).trans (le_of_eq ?_)
      simp only [N]
      field_simp
      ring
  have ht : Tendsto (fun n : ℕ => C * Real.exp (N * 2) * (1 / 2) ^ n * Real.exp (b * |x|) *
      wt N x) atTop (𝓝 (C * Real.exp (N * 2) * 0 * Real.exp (b * |x|) * wt N x)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const
      _).mul_const _
  have := ge_of_tendsto' ht fun n => key n x
  simpa using this

/-! ### An explicit form and continuity -/

theorem hasDerivAt_integral_Ioi {g : ℝ → ℂ} (hg : Continuous g) (hi : Integrable g) (x : ℝ) :
    HasDerivAt (fun x => ∫ y in Ioi x, g y) (-g x) x := by
  have h : (fun x => ∫ y in Ioi x, g y) = fun x =>
      (∫ y in Ioi 0, g y) - ∫ y in (0 : ℝ)..x, g y := by
    ext x
    rw [← intervalIntegral.integral_interval_add_Ioi (a := 0) hi.integrableOn hi.integrableOn
      (b := x)]
    ring
  rw [h]
  have := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact this.const_sub _

theorem norm_cexp_mul_le (l : ℂ) (x : ℝ) : ‖cexp (l * x)‖ ≤ Real.exp (‖l‖ * |x|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  refine (le_abs_self _).trans ((abs_re_le_norm _).trans (by simp))

/-- `V e^{l y} f` is integrable for continuous `f` of exponential growth. -/
theorem integrable_pot_exp_mul (l : ℂ) {f : ℝ → ℂ} (hc : Continuous f) {C a : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (a * |y|)) :
    Integrable fun y : ℝ => cexp (l * y) * ((pot y : ℂ) * f y) := by
  have := integrable_pot_mul (f := fun y : ℝ => cexp (l * y) * f y) (by fun_prop) (C := C)
    (b := ‖l‖ + a) fun y => by
      rw [norm_mul, add_mul, Real.exp_add]
      have h1 := norm_cexp_mul_le l y
      have h2 := hf y
      calc _ ≤ Real.exp (‖l‖ * |y|) * (C * Real.exp (a * |y|)) := by gcongr
        _ = _ := by ring
  exact this.congr (Eventually.of_forall fun y => by simp only; ring)

theorem volt_eq (l : ℂ) {f : ℝ → ℂ} (hc : Continuous f) {C a : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (a * |y|)) (x : ℝ) :
    volt l f x = (cexp (-(2 * l) * x) * (∫ y in Ioi x, cexp (2 * l * y) * ((pot y : ℂ) * f y)) -
      ∫ y in Ioi x, (pot y : ℂ) * f y) / (2 * l) := by
  have h1 := integrable_pot_exp_mul (2 * l) hc hf
  have h2 := integrable_pot_mul hc hf
  rw [← integral_const_mul, ← integral_sub (h1.const_mul _).integrableOn h2.integrableOn,
    ← integral_div, volt]
  congr 1; ext y
  have : cexp (2 * l * ((y - x : ℝ) : ℂ)) = cexp (-(2 * l) * x) * cexp (2 * l * y) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [kap, this]; ring

/-- The derivative of `volt λ f`. -/
theorem hasDerivAt_volt {l : ℂ} (hl : l ≠ 0) {f : ℝ → ℂ} (hc : Continuous f) {C a : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (a * |y|)) (x : ℝ) :
    HasDerivAt (volt l f)
      (-(cexp (-(2 * l) * x) * ∫ y in Ioi x, cexp (2 * l * y) * ((pot y : ℂ) * f y))) x := by
  rw [show volt l f = _ from funext (volt_eq l hc hf)]
  have hp := continuous_pot
  have h1 := hasDerivAt_integral_Ioi (by fun_prop) (integrable_pot_exp_mul (2 * l) hc hf) x
  have h2 := hasDerivAt_integral_Ioi (by fun_prop) (integrable_pot_mul hc hf) x
  have h3 : HasDerivAt (fun x : ℝ => cexp (-(2 * l) * x)) (cexp (-(2 * l) * x) * (-(2 * l))) x := by
    have := ((hasDerivAt_id (x : ℂ)).const_mul (-(2 * l))).cexp.comp_ofReal
    simpa using this
  convert ((h3.mul h1).sub h2).div_const (2 * l) using 1
  have h4 : cexp (-(2 * l) * x) * cexp (2 * l * x) = 1 := by rw [← Complex.exp_add]; simp
  field_simp
  simp only [neg_mul] at h4 ⊢
  linear_combination ((pot x : ℂ) * f x) * h4

theorem continuous_volt {l : ℂ} (hl : l ≠ 0) {f : ℝ → ℂ} (hc : Continuous f) {C a : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (a * |y|)) : Continuous (volt l f) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_volt hl hc hf x).continuousAt

end Froese
