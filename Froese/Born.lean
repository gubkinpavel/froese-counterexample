module

public import Froese.Scattering

/-!
# The Born expansion of the scattering amplitude (Lemma 3.1)

For `Re λ > 0` the function `n = jostL λ` satisfies `n = D(-k) - (1/(2λ)) T n` with an integral
operator `T` whose kernel is bounded by one. Two iterations give the first two terms of the
expansion of `B̃ = ampB λ`, with an exact remainder that is `O(e^{σ²/3})`, `σ = Re λ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

/-- The operator with kernel `e^{-λ|x-y| - λ(x-y)} V(y)`. -/
def scatT (l : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, cexp (-(2 * l) * (max (x - y) 0 : ℝ)) * ((pot y : ℂ) * f y)

theorem norm_scat_kernel (l : ℂ) (s : ℝ) :
    ‖cexp (-(2 * l) * (s : ℝ))‖ = Real.exp (-(2 * l.re * s)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re]

theorem norm_scat_kernel_le_one {l : ℂ} (hl : 0 ≤ l.re) (x y : ℝ) :
    ‖cexp (-(2 * l) * (max (x - y) 0 : ℝ))‖ ≤ 1 := by
  rw [norm_scat_kernel]
  apply Real.exp_le_one_iff.2
  have : 0 ≤ max (x - y) 0 := le_max_right _ _
  have : 0 ≤ 2 * l.re * max (x - y) 0 := by positivity
  linarith

theorem integrable_scat {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} (hc : Continuous f) {K : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ K) (x : ℝ) :
    Integrable fun y : ℝ => cexp (-(2 * l) * (max (x - y) 0 : ℝ)) * ((pot y : ℂ) * f y) := by
  have := integrable_pot_mul (f := fun y : ℝ => cexp (-(2 * l) * (max (x - y) 0 : ℝ)) * f y)
    (by fun_prop) (C := K) (b := 0) fun y => by
      rw [norm_mul]
      have h1 := norm_scat_kernel_le_one hl x y
      have h2 := hf y
      have h3 := norm_nonneg (f y)
      simp only [zero_mul, Real.exp_zero, mul_one]
      nlinarith
  exact this.congr (Eventually.of_forall fun y => by simp only; ring)

theorem scatT_eq {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} (hc : Continuous f) {K : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ K) (x : ℝ) :
    scatT l f x = cexp (-(2 * l) * x) * (∫ y in Iic x, cexp (2 * l * y) * ((pot y : ℂ) * f y)) +
      ∫ y in Ioi x, (pot y : ℂ) * f y := by
  have hi := integrable_scat hl hc hf x
  rw [scatT, ← intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn,
    ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
    have : max (x - y) 0 = x - y := max_eq_left (sub_nonneg.2 hy)
    have h2 : cexp (-(2 * l) * ((x - y : ℝ) : ℂ)) = cexp (-(2 * l) * x) * cexp (2 * l * y) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    simp only [this, h2]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have : max (x - y) 0 = 0 := max_eq_right (sub_nonpos.2 (le_of_lt hy))
    simp [this]

theorem continuous_scatT {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} (hc : Continuous f) {K : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ K) : Continuous (scatT l f) := by
  have hp := continuous_pot
  have hf' : ∀ y, ‖f y‖ ≤ K * Real.exp (0 * |y|) := by simpa using hf
  have h1 := integrable_pot_exp_mul (2 * l) hc hf'
  have h2 := integrable_pot_mul hc hf'
  have c1 : Continuous fun x : ℝ => ∫ y in Ioi x, cexp (2 * l * y) * ((pot y : ℂ) * f y) :=
    continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_integral_Ioi (by fun_prop) h1 x).continuousAt
  have c2 : Continuous fun x : ℝ => ∫ y in Ioi x, (pot y : ℂ) * f y :=
    continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_integral_Ioi (by fun_prop) h2 x).continuousAt
  have : scatT l f = fun x : ℝ => cexp (-(2 * l) * x) *
      ((∫ y : ℝ, cexp (2 * l * y) * ((pot y : ℂ) * f y)) -
        ∫ y in Ioi x, cexp (2 * l * y) * ((pot y : ℂ) * f y)) +
      ∫ y in Ioi x, (pot y : ℂ) * f y := by
    ext x
    rw [scatT_eq hl hc hf, ← intervalIntegral.integral_Iic_add_Ioi (b := x) h1.integrableOn
      h1.integrableOn, add_sub_cancel_right]
  rw [this]
  exact ((by fun_prop : Continuous fun x : ℝ => cexp (-(2 * l) * x)).mul
    (continuous_const.sub c1)).add c2

/-- `∫ |V(x)| e^{2σx/3} dx`. -/
def bornI (s : ℝ) : ℝ := ∫ x, |pot x| * Real.exp (2 * s / 3 * x)

theorem integrable_bornI (s : ℝ) : Integrable fun x => |pot x| * Real.exp (2 * s / 3 * x) := by
  have hp := continuous_pot
  refine (integrable_pot_exp |2 * s / 3|).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← abs_mul]
  gcongr
  exact le_abs_self _

theorem bornI_nonneg (s : ℝ) : 0 ≤ bornI s := integral_nonneg fun x => by positivity

theorem bornI_le (s : ℝ) : bornI s ≤ √Real.pi * Real.exp (s ^ 2 / 9) := by
  have h1 : ∀ x : ℝ, Real.exp (-1 * (x - s / 3) ^ 2) * Real.exp (s ^ 2 / 9) =
      Real.exp (-x ^ 2) * Real.exp (2 * s / 3 * x) := fun x => by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have h2 : Integrable fun x : ℝ => Real.exp (-1 * (x - s / 3) ^ 2) :=
    (integrable_exp_neg_mul_sq one_pos).comp_sub_right (s / 3)
  calc bornI s ≤ ∫ x, Real.exp (-1 * (x - s / 3) ^ 2) * Real.exp (s ^ 2 / 9) := by
        refine integral_mono (integrable_bornI s) (h2.mul_const _) fun x => ?_
        simp only
        rw [h1]
        gcongr
        exact abs_pot_le x
    _ = _ := by
        rw [integral_mul_const, integral_sub_right_eq_self (fun x => Real.exp (-1 * x ^ 2)),
          integral_gaussian]
        simp

theorem scatT_bound {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} {K : ℝ} (hf : ∀ y, ‖f y‖ ≤ K)
    {m y : ℝ} (hm : m ≤ y) :
    Real.exp (2 * l.re * m) * ‖scatT l f y‖ ≤ K * Real.exp (4 * l.re * m / 3) * bornI l.re := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf 0)
  have : Real.exp (2 * l.re * m) * ‖scatT l f y‖ =
      ‖∫ z : ℝ, ((Real.exp (2 * l.re * m) : ℝ) : ℂ) *
        (cexp (-(2 * l) * (max (y - z) 0 : ℝ)) * ((pot z : ℂ) * f z))‖ := by
    rw [integral_const_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, scatT]
  rw [this, bornI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_bornI _).const_mul _)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_scat_kernel, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have key : Real.exp (2 * l.re * m) * Real.exp (-(2 * l.re * max (y - z) 0)) ≤
      Real.exp (4 * l.re * m / 3) * Real.exp (2 * l.re / 3 * z) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : 0 ≤ max (y - z) 0 := le_max_right _ _
    have h2 : y - z ≤ max (y - z) 0 := le_max_left _ _
    have h3 : m - 3 * max (y - z) 0 ≤ z := by linarith
    nlinarith
  calc _ = (Real.exp (2 * l.re * m) * Real.exp (-(2 * l.re * max (y - z) 0))) *
        (|pot z| * ‖f z‖) := by ring
    _ ≤ (Real.exp (4 * l.re * m / 3) * Real.exp (2 * l.re / 3 * z)) * (|pot z| * K) := by
        gcongr; exact hf z
    _ = _ := by ring

theorem scatT_scatT_bound {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} {K : ℝ} (hf : ∀ y, ‖f y‖ ≤ K)
    (x : ℝ) : Real.exp (2 * l.re * x) * ‖scatT l (scatT l f) x‖ ≤
      K * bornI l.re ^ 2 * Real.exp (2 * l.re / 3 * x) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf 0)
  have hI := bornI_nonneg l.re
  have : Real.exp (2 * l.re * x) * ‖scatT l (scatT l f) x‖ =
      ‖∫ z : ℝ, ((Real.exp (2 * l.re * x) : ℝ) : ℂ) *
        (cexp (-(2 * l) * (max (x - z) 0 : ℝ)) * ((pot z : ℂ) * scatT l f z))‖ := by
    rw [integral_const_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rfl
  have h0 : K * bornI l.re ^ 2 * Real.exp (2 * l.re / 3 * x) =
      K * bornI l.re * Real.exp (2 * l.re / 3 * x) * bornI l.re := by ring
  rw [this, h0]
  nth_rw 2 [bornI]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_bornI _).const_mul _)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_scat_kernel, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (2 * l.re * x) * Real.exp (-(2 * l.re * max (x - z) 0)) =
      Real.exp (2 * l.re * min x z) := by
    rw [← Real.exp_add]
    congr 1
    rcases le_total x z with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have h2 := scatT_bound hl hf (min_le_right x z)
  have h3 : Real.exp (4 * l.re * min x z / 3) ≤
      Real.exp (2 * l.re / 3 * x) * Real.exp (2 * l.re / 3 * z) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [min_le_left x z, min_le_right x z]
  calc _ = |pot z| * ((Real.exp (2 * l.re * x) * Real.exp (-(2 * l.re * max (x - z) 0))) *
        ‖scatT l f z‖) := by ring
    _ ≤ |pot z| * (K * (Real.exp (2 * l.re / 3 * x) * Real.exp (2 * l.re / 3 * z)) *
          bornI l.re) := by
        rw [h1]
        exact mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (abs_nonneg _)
    _ = _ := by ring

/-- The remainder in the Born expansion. -/
theorem born_remainder_bound {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} {K : ℝ} (hf : ∀ y, ‖f y‖ ≤ K) :
    ‖∫ x : ℝ, cexp (2 * l * x) * ((pot x : ℂ) * scatT l (scatT l f) x)‖ ≤
      K * bornI l.re ^ 3 := by
  have hI := bornI_nonneg l.re
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf 0)
  have : K * bornI l.re ^ 3 = K * bornI l.re ^ 2 * bornI l.re := by ring
  rw [this]
  nth_rw 2 [bornI]
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_bornI _).const_mul _)
    (Eventually.of_forall fun x => ?_)
  have h1 : ‖cexp (2 * l * x)‖ = Real.exp (2 * l.re * x) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_re]
  rw [norm_mul, norm_mul, h1, norm_real, Real.norm_eq_abs]
  calc _ = |pot x| * (Real.exp (2 * l.re * x) * ‖scatT l (scatT l f) x‖) := by ring
    _ ≤ |pot x| * (K * bornI l.re ^ 2 * Real.exp (2 * l.re / 3 * x)) := by
        exact mul_le_mul_of_nonneg_left (scatT_scatT_bound hl hf x) (abs_nonneg _)
    _ = _ := by ring

theorem norm_scatT_le {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} {K : ℝ} (hf : ∀ y, ‖f y‖ ≤ K)
    (x : ℝ) : ‖scatT l f x‖ ≤ K * potI 0 := by
  rw [potI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_pot_exp 0).const_mul _)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
  have hK : 0 ≤ K := (norm_nonneg _).trans (hf 0)
  calc _ ≤ 1 * (|pot y| * K) := by
        gcongr
        · exact norm_scat_kernel_le_one hl x y
        · exact hf y
    _ = _ := by ring

/-! ### The expansion -/

/-- `n` is bounded for `Re λ ≥ 0`, `|λ| ≥ 1`. -/
theorem norm_jostL_le {l : ℂ} (hl : 0 ≤ l.re) (h1 : 1 ≤ ‖l‖) (x : ℝ) :
    ‖jostL l x‖ ≤ 2 * jostK 0 :=
  norm_jost_le (by simpa using hl) (by simpa using h1) _

theorem jostL_eq_scatT {l : ℂ} (hl : 0 ≤ l.re) (h1 : 1 ≤ ‖l‖) (x : ℝ) :
    jostL l x = detM l - 1 / (2 * l) * scatT l (jostL l) x := by
  have h0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [scatT_eq hl (continuous_jostL h0) (norm_jostL_le hl h1)]
  exact jostL_eq h0 x

theorem scatT_affine {l : ℂ} (hl : 0 ≤ l.re) {f : ℝ → ℂ} (hc : Continuous f) {K : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ K) (a b : ℂ) (x : ℝ) :
    scatT l (fun y => a - b * f y) x = a * scatT l (fun _ => 1) x - b * scatT l f x := by
  rw [scatT, scatT, scatT, ← integral_const_mul, ← integral_const_mul, ← integral_sub]
  · congr 1; ext y; ring
  · exact (integrable_scat hl continuous_const (K := 1) (by simp) x).const_mul _
  · exact (integrable_scat hl hc hf x).const_mul _

/-- The quadratic term, `S = 2U`. -/
def bornS (l : ℂ) : ℂ := ∫ x : ℝ, cexp (2 * l * x) * ((pot x : ℂ) * scatT l (fun _ => 1) x)

/-- The third order remainder. -/
def bornR (l : ℂ) : ℂ :=
  ∫ x : ℝ, cexp (2 * l * x) * ((pot x : ℂ) * scatT l (scatT l (jostL l)) x)

theorem norm_bornR_le {l : ℂ} (hl : 0 ≤ l.re) (h1 : 1 ≤ ‖l‖) :
    ‖bornR l‖ ≤ 2 * jostK 0 * bornI l.re ^ 3 :=
  born_remainder_bound hl (norm_jostL_le hl h1)

/-- The Born expansion with an exact remainder. -/
theorem ampB_eq {l : ℂ} (hl : 0 ≤ l.re) (h1 : 1 ≤ ‖l‖) :
    ampB l = detM l * (∫ x : ℝ, cexp (2 * l * x) * (pot x : ℂ)) - detM l / (2 * l) * bornS l +
      bornR l / (4 * l ^ 2) := by
  have h0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  set K := 2 * jostK 0
  have hn := norm_jostL_le hl h1
  have hcn := continuous_jostL h0
  have hT := norm_scatT_le hl hn
  have hcT := continuous_scatT hl hcn hn
  have hcTT := continuous_scatT hl hcT hT
  have hTT := norm_scatT_le hl hT
  have h1b : ∀ _ : ℝ, ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hcT1 := continuous_scatT hl continuous_const h1b
  have hT1 := norm_scatT_le hl h1b
  have expn : ∀ x, jostL l x = detM l - detM l / (2 * l) * scatT l (fun _ => 1) x +
      1 / (4 * l ^ 2) * scatT l (scatT l (jostL l)) x := by
    intro x
    have h2 : scatT l (jostL l) x = detM l * scatT l (fun _ => 1) x -
        1 / (2 * l) * scatT l (scatT l (jostL l)) x := by
      rw [← scatT_affine hl hcT hT]
      congr 1
      ext y
      exact jostL_eq_scatT hl h1 y
    rw [jostL_eq_scatT hl h1, h2]
    field_simp
    ring
  have i1 := integrable_pot_exp_mul (2 * l) (f := fun _ => 1) continuous_const (C := 1) (a := 0)
    (by simp)
  have i2 := integrable_pot_exp_mul (2 * l) hcT1 (C := 1 * potI 0) (a := 0) (by simpa using hT1)
  have i3 := integrable_pot_exp_mul (2 * l) hcTT (C := K * potI 0 * potI 0) (a := 0)
    (by simpa using hTT)
  have : ampB l = ∫ x : ℝ, (detM l * (cexp (2 * l * x) * ((pot x : ℂ) * 1)) - detM l / (2 * l) *
      (cexp (2 * l * x) * ((pot x : ℂ) * scatT l (fun _ => 1) x)) + 1 / (4 * l ^ 2) *
      (cexp (2 * l * x) * ((pot x : ℂ) * scatT l (scatT l (jostL l)) x))) := by
    rw [ampB]; congr 1; ext x; rw [expn x]; ring
  have i12 : Integrable fun x : ℝ => detM l * (cexp (2 * l * x) * ((pot x : ℂ) * 1)) -
      detM l / (2 * l) * (cexp (2 * l * x) * ((pot x : ℂ) * scatT l (fun _ => 1) x)) :=
    (i1.const_mul _).sub (i2.const_mul _)
  rw [this, integral_add i12 (i3.const_mul _), integral_sub (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_const_mul, bornS, bornR]
  simp only [mul_one]
  ring

end Froese
