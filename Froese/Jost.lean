module

public import Froese.Volterra

/-!
# The Jost solution

`jost λ` is the sum of the iterates `voltIt λ n = (volt λ)^n 1`. It is the unique solution of
`m = 1 + volt λ m` of exponential growth. The iterates decay geometrically, with constants that
depend only on a bound for `‖λ‖`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

/-- The iterates `(volt λ)^n 1`. -/
def voltIt (l : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ => 1
  | n + 1 => volt l (voltIt l n)

/-- The constant in the bounds for the iterates. -/
def jostK (b : ℝ) : ℝ := Real.exp (2 * potM (2 * b) * 2) * Real.exp (2 * potM (2 * b) * 2)

theorem jostK_pos (b : ℝ) : 0 < jostK b := by unfold jostK; positivity

theorem voltIt_bound_of {l : ℂ} {b : ℝ} (hb0 : 0 ≤ b)
    (hk : ∀ x y, x < y → ‖kap l (y - x)‖ ≤ Real.exp (b * |x|) * Real.exp (b * |y|))
    (n : ℕ) (x : ℝ) :
    ‖voltIt l n x‖ ≤ jostK b * (1 / 2) ^ n * Real.exp (b * |x|) := by
  set N := 2 * potM (2 * b) with hNdef
  have hM := potM_pos (2 * b)
  have hN : 0 < N := by positivity
  have key : ∀ n : ℕ, ∀ y, ‖voltIt l n y‖ ≤ Real.exp (N * 2) * (1 / 2) ^ n *
      Real.exp (b * |y|) * wt N y := by
    intro n
    induction n with
    | zero =>
      intro y
      have h1 := one_le_wt hN.le y
      have h2 : 1 ≤ Real.exp (b * |y|) := Real.one_le_exp (by positivity)
      simp only [voltIt, norm_one, pow_zero, mul_one]
      nlinarith
    | succ n ih =>
      intro y
      refine (volt_bound hk hN ih y).trans (le_of_eq ?_)
      simp only [N]
      field_simp
      ring
  refine (key n x).trans ?_
  calc _ ≤ Real.exp (N * 2) * (1 / 2) ^ n * Real.exp (b * |x|) * Real.exp (N * 2) := by
        gcongr; exact wt_le hN.le x
    _ = _ := by rw [jostK]; ring

theorem voltIt_bound {l : ℂ} {b : ℝ} (hb : 2 * ‖l‖ + 1 ≤ b) (n : ℕ) (x : ℝ) :
    ‖voltIt l n x‖ ≤ jostK b * (1 / 2) ^ n * Real.exp (b * |x|) :=
  voltIt_bound_of (le_trans (by positivity) hb) (fun x y _ => norm_kap_le_exp hb x y) n x

theorem voltIt_bound' (l : ℂ) (n : ℕ) (x : ℝ) : ‖voltIt l n x‖ ≤
    jostK (2 * ‖l‖ + 1) * (1 / 2) ^ n * Real.exp ((2 * ‖l‖ + 1) * |x|) :=
  voltIt_bound le_rfl n x

theorem continuous_voltIt {l : ℂ} (hl : l ≠ 0) (n : ℕ) : Continuous (voltIt l n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_volt hl ih (voltIt_bound' l n)

/-- `m(x)`, where `e^{λx} m(x)` is the Jost solution at `+∞`. -/
def jost (l : ℂ) (x : ℝ) : ℂ := ∑' n, voltIt l n x

theorem summable_half (c d : ℝ) : Summable fun n : ℕ => c * (1 / 2) ^ n * d :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c).mul_right d

theorem tsum_half (c d : ℝ) : ∑' n : ℕ, c * (1 / 2) ^ n * d = 2 * c * d := by
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_two]; ring

theorem summable_voltIt (l : ℂ) (x : ℝ) : Summable fun n => voltIt l n x :=
  Summable.of_norm_bounded (summable_half _ _) (voltIt_bound' l · x)

theorem jost_bound {l : ℂ} {b : ℝ} (hb : 2 * ‖l‖ + 1 ≤ b) (x : ℝ) :
    ‖jost l x‖ ≤ 2 * jostK b * Real.exp (b * |x|) := by
  rw [← tsum_half]
  exact tsum_of_norm_bounded (summable_half _ _).hasSum (voltIt_bound hb · x)

/-- For `Re λ < 0` and `|λ| ≥ 1` the Jost solution `m` is bounded by an absolute constant. -/
theorem norm_jost_le {l : ℂ} (hl : l.re ≤ 0) (h1 : 1 ≤ ‖l‖) (x : ℝ) :
    ‖jost l x‖ ≤ 2 * jostK 0 := by
  have hk : ∀ x y, x < y → ‖kap l (y - x)‖ ≤ Real.exp (0 * |x|) * Real.exp (0 * |y|) := by
    intro x y hxy
    have h2 : ‖cexp (2 * l * ((y - x : ℝ) : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      have : (2 * l * ((y - x : ℝ) : ℂ)).re = 2 * l.re * (y - x) := by
        rw [re_mul_ofReal]; simp
      rw [this]
      nlinarith
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [kap, norm_div, div_le_one (by simp; exact norm_pos_iff.1 (by linarith))]
    have h3 := norm_sub_le (cexp (2 * l * ((y - x : ℝ) : ℂ))) 1
    rw [norm_one] at h3
    rw [norm_mul, norm_ofNat]
    linarith
  have := tsum_of_norm_bounded (summable_half _ _).hasSum (voltIt_bound_of le_rfl hk · x)
  rw [tsum_half] at this
  simpa [jost] using this

theorem continuous_jost {l : ℂ} (hl : l ≠ 0) : Continuous (jost l) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hb : 0 ≤ 2 * ‖l‖ + 1 := by positivity
  have hK := (jostK_pos (2 * ‖l‖ + 1)).le
  have : ContinuousOn (jost l) (Metric.ball 0 (|x| + 1)) := by
    refine continuousOn_tsum (fun n => (continuous_voltIt hl n).continuousOn)
      (summable_half (jostK (2 * ‖l‖ + 1)) (Real.exp ((2 * ‖l‖ + 1) * (|x| + 1))))
      fun n y hy => (voltIt_bound' l n y).trans ?_
    have : |y| ≤ |x| + 1 := by simpa using (mem_ball_zero_iff.1 hy).le
    gcongr
  exact this.continuousAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- Termwise integration of the Jost series. -/
theorem hasSum_integral_voltIt {l : ℂ} (hl : l ≠ 0) {g : ℝ → ℂ} (hg : Continuous g) {A a : ℝ}
    (h : ∀ y, ‖g y‖ ≤ A * Real.exp (a * |y|)) (s : Set ℝ) :
    HasSum (fun n => ∫ y in s, g y * ((pot y : ℂ) * voltIt l n y))
      (∫ y in s, g y * ((pot y : ℂ) * jost l y)) := by
  set b := 2 * ‖l‖ + 1
  have hp := continuous_pot
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h 0)
  have hK := (jostK_pos b).le
  have hle : ∀ n y, ‖g y * ((pot y : ℂ) * voltIt l n y)‖ ≤
      A * jostK b * (1 / 2) ^ n * (|pot y| * Real.exp ((a + b) * |y|)) := by
    intro n y
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ A * Real.exp (a * |y|) * (|pot y| * (jostK b * (1 / 2) ^ n * Real.exp (b * |y|))) := by
          gcongr
          · exact h y
          · exact voltIt_bound' l n y
      _ = _ := by rw [add_mul a b, Real.exp_add]; ring
  have hi : ∀ n, Integrable (fun y => g y * ((pot y : ℂ) * voltIt l n y)) (volume.restrict s) := by
    intro n
    have := continuous_voltIt hl n
    exact (((integrable_pot_exp (a + b)).const_mul _).mono' (by fun_prop)
      (Eventually.of_forall (hle n))).restrict
  have hs : Summable fun n => ∫ y in s, ‖g y * ((pot y : ℂ) * voltIt l n y)‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
      (summable_half (A * jostK b) (∫ y in s, |pot y| * Real.exp ((a + b) * |y|)))
    rw [← integral_const_mul]
    exact integral_mono (hi n).norm ((integrable_pot_exp (a + b)).const_mul _).restrict (hle n)
  have := hasSum_integral_of_summable_integral_norm hi hs
  convert this using 2
  ext y
  rw [tsum_mul_left, tsum_mul_left, jost]

theorem volt_jost {l : ℂ} (hl : l ≠ 0) (x : ℝ) :
    HasSum (fun n => voltIt l (n + 1) x) (volt l (jost l) x) :=
  hasSum_integral_voltIt hl (g := fun y => kap l (y - x)) (by fun_prop)
    (fun y => norm_kap_le_exp le_rfl x y) _

/-- The integral equation for the Jost solution. -/
theorem jost_eq {l : ℂ} (hl : l ≠ 0) (x : ℝ) : jost l x = 1 + volt l (jost l) x := by
  rw [jost, (summable_voltIt l x).tsum_eq_zero_add, (volt_jost hl x).tsum_eq]
  rfl

theorem volt_sub (l : ℂ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {A a B b : ℝ} (h : ∀ y, ‖f y‖ ≤ A * Real.exp (a * |y|))
    (h' : ∀ y, ‖g y‖ ≤ B * Real.exp (b * |y|)) (x : ℝ) :
    volt l (fun y => f y - g y) x = volt l f x - volt l g x := by
  have hk : ∀ y, ‖kap l (y - x)‖ ≤ Real.exp ((2 * ‖l‖ + 1) * |x|) *
    Real.exp ((2 * ‖l‖ + 1) * |y|) := fun y => norm_kap_le_exp le_rfl x y
  have key : ∀ {f : ℝ → ℂ} {A a : ℝ}, Continuous f → (∀ y, ‖f y‖ ≤ A * Real.exp (a * |y|)) →
      Integrable fun y => kap l (y - x) * ((pot y : ℂ) * f y) := by
    intro f A a hf h
    have := integrable_pot_mul (f := fun y => kap l (y - x) * f y) (by fun_prop)
      (C := Real.exp ((2 * ‖l‖ + 1) * |x|) * A) (b := (2 * ‖l‖ + 1) + a) fun y => by
        rw [norm_mul, add_mul _ a, Real.exp_add (_ * |y|)]
        calc _ ≤ (Real.exp ((2 * ‖l‖ + 1) * |x|) * Real.exp ((2 * ‖l‖ + 1) * |y|)) *
              (A * Real.exp (a * |y|)) := by gcongr; exacts [hk y, h y]
          _ = _ := by ring
    exact this.congr (Eventually.of_forall fun y => by simp only; ring)
  rw [volt, volt, volt, ← integral_sub (key hf h).integrableOn (key hg h').integrableOn]
  congr 1; ext y; ring

theorem volt_const_mul (l c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    volt l (fun y => c * f y) x = c * volt l f x := by
  rw [volt, volt, ← integral_const_mul]
  congr 1; ext y; ring

/-- `m = 1 + volt λ m` determines `m`: more generally `u = c + volt λ u` implies `u = c m`. -/
theorem eq_mul_jost {l : ℂ} (hl : l ≠ 0) {u : ℝ → ℂ} (hu : Continuous u) {A a : ℝ}
    (h : ∀ y, ‖u y‖ ≤ A * Real.exp (a * |y|)) {c : ℂ} (hc : ∀ x, u x = c + volt l u x) (x : ℝ) :
    u x = c * jost l x := by
  have hm := continuous_jost hl
  set b := 2 * ‖l‖ + 1
  have h2 : ∀ y, ‖c * jost l y‖ ≤ (‖c‖ * (2 * jostK b)) * Real.exp (b * |y|) := fun y => by
    rw [norm_mul, mul_assoc]; gcongr; exact jost_bound le_rfl y
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h 0)
  have hK := (jostK_pos b).le
  have h3 : ∀ y, ‖u y - c * jost l y‖ ≤ (A + ‖c‖ * (2 * jostK b)) * Real.exp (max a b * |y|) := by
    intro y
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ((h y).trans ?_) ((h2 y).trans ?_)
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_right _ _
  refine sub_eq_zero.1 (volt_unique (l := l) h3 (fun x => ?_) x)
  rw [volt_sub l hu (by fun_prop) h h2, volt_const_mul, hc x]
  nth_rw 1 [jost_eq hl x]
  ring

end Froese
