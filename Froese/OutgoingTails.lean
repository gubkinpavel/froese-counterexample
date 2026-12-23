module

public import Froese.FredholmSeries

/-!
# Superexponentially small tails

Tail estimates used in the characterization of the zeros of `D` by outgoing solutions, and the
behaviour of the Jost solution `m` at `-∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Asymptotics

namespace Froese

theorem norm_tail_le {g : ℝ → ℂ} {A b : ℝ} (hg : ∀ y, ‖g y‖ ≤ A * Real.exp (b * |y|)) (c : ℂ)
    (a : ℝ) (y : ℝ) : ‖cexp (c * y) * ((pot y : ℂ) * g y)‖ * Real.exp (a * |y|) ≤
      A * (|pot y| * Real.exp ((‖c‖ + b + a) * |y|)) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hg 0)
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ Real.exp (‖c‖ * |y|) * (|pot y| * (A * Real.exp (b * |y|))) * Real.exp (a * |y|) := by
        gcongr
        · exact norm_cexp_mul_le _ _
        · exact hg y
    _ = _ := by rw [add_mul, add_mul, Real.exp_add, Real.exp_add]; ring

theorem tail_Ioi {g : ℝ → ℂ} {A b : ℝ} (hg : ∀ y, ‖g y‖ ≤ A * Real.exp (b * |y|)) (c : ℂ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ C, ∀ x : ℝ,
      ‖∫ y in Ioi x, cexp (c * y) * ((pot y : ℂ) * g y)‖ ≤ C * Real.exp (-a * x) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hg 0)
  refine ⟨A * potI (‖c‖ + b + a), fun x => ?_⟩
  have hi := ((integrable_pot_exp (‖c‖ + b + a)).const_mul A).mul_const (Real.exp (-a * x))
  refine (norm_integral_le_of_norm_le hi.integrableOn
    ((ae_restrict_mem measurableSet_Ioi).mono fun y hy => ?_)).trans
    ((setIntegral_le_integral hi (Eventually.of_forall fun y => by positivity)).trans_eq
      (by rw [integral_mul_const, integral_const_mul, potI]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (norm_tail_le hg c a y) (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp ?_)
  have : x < y := hy
  nlinarith [le_abs_self y]

theorem tail_Iic {g : ℝ → ℂ} {A b : ℝ} (hg : ∀ y, ‖g y‖ ≤ A * Real.exp (b * |y|)) (c : ℂ)
    {a : ℝ} (ha : 0 ≤ a) : ∃ C, ∀ x : ℝ,
      ‖∫ y in Iic x, cexp (c * y) * ((pot y : ℂ) * g y)‖ ≤ C * Real.exp (a * x) := by
  obtain ⟨C, hC⟩ := tail_Ioi (g := fun y => g (-y)) (A := A) (b := b)
    (fun y => by simpa using hg (-y)) (-c) ha
  refine ⟨C, fun x => ?_⟩
  have h := hC (-x)
  rw [← integral_comp_neg_Iic] at h
  simpa [pot_neg] using h

theorem isBigO_exp_of_le {g : ℝ → ℂ} {C a : ℝ} {l : Filter ℝ}
    (h : ∀ᶠ x in l, ‖g x‖ ≤ C * Real.exp (a * x)) : g =O[l] fun x => Real.exp (a * x) :=
  IsBigO.of_bound C (h.mono fun x hx => by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])

/-- `volt λ f` is superexponentially small at `+∞`. -/
theorem volt_isBigO (l : ℂ) {f : ℝ → ℂ} (hc : Continuous f) {A b : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ A * Real.exp (b * |y|)) {a : ℝ} (ha : 0 < a) :
    volt l f =O[atTop] fun x => Real.exp (-a * x) := by
  obtain ⟨C1, h1⟩ := tail_Ioi hf (2 * l) (a := a + ‖-(2 * l)‖) (by positivity)
  obtain ⟨C2, h2⟩ := tail_Ioi hf 0 ha.le
  refine isBigO_exp_of_le (C := (C1 + C2) * ‖(2 * l)⁻¹‖) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h2' := h2 x
  simp only [zero_mul, Complex.exp_zero, one_mul] at h2'
  rw [volt_eq l hc hf, div_eq_mul_inv, norm_mul]
  have h3 : ‖cexp (-(2 * l) * x) * ∫ y in Ioi x, cexp (2 * l * y) * ((pot y : ℂ) * f y)‖ ≤
      C1 * Real.exp (-a * x) := by
    rw [norm_mul]
    calc _ ≤ Real.exp (‖-(2 * l)‖ * |x|) * (C1 * Real.exp (-(a + ‖-(2 * l)‖) * x)) := by
          gcongr
          · exact norm_cexp_mul_le _ _
          · exact h1 x
      _ = C1 * (Real.exp (‖-(2 * l)‖ * x) * Real.exp (-(a + ‖-(2 * l)‖) * x)) := by
          rw [abs_of_nonneg hx]; ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc _ ≤ (C1 * Real.exp (-a * x) + C2 * Real.exp (-a * x)) * ‖(2 * l)⁻¹‖ := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h3 h2')
    _ = _ := by ring

/-- At `-∞`, `m(x) = D + β e^{-2λx} + (superexponentially small)`. -/
theorem jost_atBot {k : ℂ} (hk : k ≠ 0) : ∃ (β : ℂ) (E : ℝ → ℂ),
    (∀ x, jost (I * k) x = fredholmD pot k + β * cexp (-(2 * (I * k)) * x) + E x) ∧
    ∀ a : ℝ, 0 < a → E =O[atBot] fun x => Real.exp (a * x) := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  rw [fredholmD_eq_jost hk]
  set l := I * k
  have hc := continuous_jost hl
  have hf := jost_bound (l := l) le_rfl
  have i1 := integrable_pot_exp_mul (2 * l) hc hf
  have i2 := integrable_pot_mul hc hf
  refine ⟨(∫ y : ℝ, cexp (2 * l * y) * ((pot y : ℂ) * jost l y)) / (2 * l), fun x =>
    -(cexp (-(2 * l) * x) * (∫ y in Iic x, cexp (2 * l * y) * ((pot y : ℂ) * jost l y)) -
      ∫ y in Iic x, (pot y : ℂ) * jost l y) / (2 * l), fun x => ?_, fun a ha => ?_⟩
  · have e1 := intervalIntegral.integral_Iic_add_Ioi (b := x) i1.integrableOn i1.integrableOn
    have e2 := intervalIntegral.integral_Iic_add_Ioi (b := x) i2.integrableOn i2.integrableOn
    nth_rw 1 [jost_eq hl x]
    rw [volt_eq l hc hf, ← e1, ← e2]
    field_simp
    ring
  · obtain ⟨C1, h1⟩ := tail_Iic hf (2 * l) (a := a + ‖-(2 * l)‖) (by positivity)
    obtain ⟨C2, h2⟩ := tail_Iic hf 0 ha.le
    refine isBigO_exp_of_le (C := (C1 + C2) * ‖(2 * l)⁻¹‖) ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    have h2' := h2 x
    simp only [zero_mul, Complex.exp_zero, one_mul] at h2'
    rw [div_eq_mul_inv, norm_mul, norm_neg]
    have h3 : ‖cexp (-(2 * l) * x) * ∫ y in Iic x, cexp (2 * l * y) * ((pot y : ℂ) * jost l y)‖ ≤
        C1 * Real.exp (a * x) := by
      rw [norm_mul]
      calc _ ≤ Real.exp (‖-(2 * l)‖ * |x|) * (C1 * Real.exp ((a + ‖-(2 * l)‖) * x)) := by
            gcongr
            · exact norm_cexp_mul_le _ _
            · exact h1 x
        _ = C1 * (Real.exp (‖-(2 * l)‖ * -x) * Real.exp ((a + ‖-(2 * l)‖) * x)) := by
            rw [abs_of_nonpos hx]; ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    calc _ ≤ (C1 * Real.exp (a * x) + C2 * Real.exp (a * x)) * ‖(2 * l)⁻¹‖ := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add h3 h2')
      _ = _ := by ring

/-- `A + B e^{cx}` with `c ≠ 0` is superexponentially small only if `A = B = 0`. -/
theorem const_exp_eq_zero {A B c : ℂ} (hc : c ≠ 0)
    (h : ∀ a : ℝ, 0 < a → (fun x : ℝ => A + B * cexp (c * x)) =O[atTop]
      fun x => Real.exp (-a * x)) : A = 0 ∧ B = 0 := by
  have ht : Tendsto (fun x : ℝ => Real.exp (-1 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h0 : Tendsto (fun x : ℝ => A + B * cexp (c * x)) atTop (𝓝 0) :=
    (h 1 one_pos).trans_tendsto ht
  have hA : A = 0 := by
    have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
    set s : ℝ := 1 / ‖c‖
    have hs1 : ‖c * s‖ = 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; simp only [s]; field_simp
    have hs : cexp (c * s) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
      rw [hn] at hs1
      have h2 : ‖(n : ℂ) * (2 * Real.pi * I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
        simp [abs_of_pos Real.pi_pos]
      rw [h2] at hs1
      rcases eq_or_ne n 0 with h3 | h3
      · simp [h3] at hs1
      · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h3
        nlinarith [Real.pi_gt_three]
    have h1 := (h0.comp (tendsto_atTop_add_const_right _ s tendsto_id)).sub
      (h0.const_mul (cexp (c * s)))
    have h2 : (fun x : ℝ => A * (1 - cexp (c * s))) =
        fun x => ((fun x : ℝ => A + B * cexp (c * x)) ∘ fun x => id x + s) x -
          cexp (c * s) * (A + B * cexp (c * x)) := by
      ext x
      have : cexp (c * ((x + s : ℝ) : ℂ)) = cexp (c * x) * cexp (c * s) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      simp only [Function.comp_apply, id, this]
      ring
    rw [← h2, mul_zero, sub_zero] at h1
    have := tendsto_nhds_unique tendsto_const_nhds h1
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hs.symm)
  refine ⟨hA, ?_⟩
  have h2 : (fun _ : ℝ => B) =O[atTop] fun x => Real.exp (-1 * x) := by
    have e : (fun x : ℝ => Real.exp (-(‖c‖ + 1) * x) * Real.exp (‖c‖ * x)) =
        fun x => Real.exp (-1 * x) := by ext x; rw [← Real.exp_add]; ring_nf
    obtain ⟨C, hC⟩ := (h (‖c‖ + 1) (by positivity)).bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC, eventually_ge_atTop 0] with x hx hx0
    rw [hA, zero_add, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hx
    have h3 : Real.exp (-(‖c‖ * x)) ≤ ‖cexp (c * x)‖ := by
      rw [Complex.norm_exp, re_mul_ofReal]
      apply Real.exp_le_exp.2
      nlinarith [neg_abs_le c.re, abs_re_le_norm c]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← congrFun e x, ← mul_assoc]
    calc ‖B‖ = ‖B‖ * Real.exp (-(‖c‖ * x)) * Real.exp (‖c‖ * x) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ ‖B‖ * ‖cexp (c * x)‖ * Real.exp (‖c‖ * x) := by gcongr
      _ ≤ _ := by gcongr
  exact tendsto_nhds_unique tendsto_const_nhds (h2.trans_tendsto ht)

end Froese
