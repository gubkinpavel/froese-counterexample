module

public import Froese.OutgoingTails

/-!
# Zeros of the determinant and outgoing solutions

For `k ≠ 0`, `D(k) = 0` if and only if `-f'' + V f = k² f` has a nonzero outgoing solution.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set Asymptotics

namespace Froese

theorem hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (c * x)) (cexp (c * x) * c) x := by
  have := ((hasDerivAt_id (x : ℂ)).const_mul c).cexp.comp_ofReal
  simpa using this

/-- The derivative of `volt λ f`. -/
def voltD (l : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(cexp (-(2 * l) * x) * ∫ y in Ioi x, cexp (2 * l * y) * ((pot y : ℂ) * f y))

theorem hasDerivAt_voltD (l : ℂ) {f : ℝ → ℂ} (hc : Continuous f) {C a : ℝ}
    (hf : ∀ y, ‖f y‖ ≤ C * Real.exp (a * |y|)) (x : ℝ) :
    HasDerivAt (voltD l f) (-(2 * l) * voltD l f x + (pot x : ℂ) * f x) x := by
  have hp := continuous_pot
  have h1 := hasDerivAt_integral_Ioi (by fun_prop) (integrable_pot_exp_mul (2 * l) hc hf) x
  refine ((hasDerivAt_cexp_mul (-(2 * l)) x).mul h1).neg.congr_deriv ?_
  have h4 : cexp (-(2 * l) * x) * cexp (2 * l * x) = 1 := by rw [← Complex.exp_add]; simp
  rw [voltD]
  linear_combination ((pot x : ℂ) * f x) * h4

theorem contDiff_two_of {f f1 f2 : ℝ → ℂ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (hc : Continuous f2) :
    ContDiff ℝ 2 f ∧ ∀ x, deriv (deriv f) x = f2 x := by
  have e1 : deriv f = f1 := funext fun x => (h1 x).deriv
  have e2 : deriv f1 = f2 := funext fun x => (h2 x).deriv
  refine ⟨?_, fun x => by rw [e1, e2]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv]
  exact ⟨fun x => (h2 x).differentiableAt, by rw [e2]; exact hc⟩

/-- `e^{λx} m(x)` solves the Schrödinger equation. -/
theorem jost_solution {k : ℂ} (hk : k ≠ 0) :
    ContDiff ℝ 2 (fun x : ℝ => cexp (I * k * x) * jost (I * k) x) ∧
    ∀ x, -deriv (deriv fun x : ℝ => cexp (I * k * x) * jost (I * k) x) x +
      (pot x : ℂ) * (cexp (I * k * x) * jost (I * k) x) =
        k ^ 2 * (cexp (I * k * x) * jost (I * k) x) := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  set l := I * k with hldef
  have hlk : l ^ 2 = -k ^ 2 := by rw [hldef]; linear_combination k ^ 2 * I_sq
  have hc := continuous_jost hl
  have hf := jost_bound (l := l) le_rfl
  have hp := continuous_pot
  have d0 : ∀ x, HasDerivAt (jost l) (voltD l (jost l) x) x := by
    intro x
    have : jost l = fun x => 1 + volt l (jost l) x := funext (jost_eq hl)
    nth_rw 1 [this]
    exact (hasDerivAt_volt hl hc hf x).const_add 1
  have d1 := hasDerivAt_voltD l hc hf
  have e1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (l * x) * jost l x)
      (cexp (l * x) * (l * jost l x + voltD l (jost l) x)) x := fun x =>
    ((hasDerivAt_cexp_mul l x).mul (d0 x)).congr_deriv (by ring)
  have e2 : ∀ x : ℝ, HasDerivAt
      (fun x : ℝ => cexp (l * x) * (l * jost l x + voltD l (jost l) x))
      ((l ^ 2 + pot x) * (cexp (l * x) * jost l x)) x := fun x =>
    ((hasDerivAt_cexp_mul l x).mul (((d0 x).const_mul l).add (d1 x))).congr_deriv (by
      simp only [Pi.add_apply]; ring)
  obtain ⟨h1, h2⟩ := contDiff_two_of e1 e2 (by fun_prop)
  refine ⟨h1, fun x => ?_⟩
  rw [h2, hlk]; ring

theorem jost_sub_one_isBigO {l : ℂ} (hl : l ≠ 0) {a : ℝ} (ha : 0 < a) :
    (fun x => jost l x - 1) =O[atTop] fun x => Real.exp (-a * x) := by
  have : (fun x => jost l x - 1) = volt l (jost l) := by
    ext x; rw [jost_eq hl x]; ring
  rw [this]
  exact volt_isBigO l (continuous_jost hl) (jost_bound le_rfl) ha

theorem exp_isBigO_atBot (c : ℂ) :
    (fun x : ℝ => cexp (c * x)) =O[atBot] fun x => Real.exp (-‖c‖ * x) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_le_atBot 0] with x hx
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := norm_cexp_mul_le c x
  rwa [abs_of_nonpos hx, mul_neg, ← neg_mul] at this

theorem mul_exp_isBigO_atBot (c : ℂ) {E : ℝ → ℂ}
    (hE : ∀ a : ℝ, 0 < a → E =O[atBot] fun x => Real.exp (a * x)) {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => cexp (c * x) * E x) =O[atBot] fun x => Real.exp (a * x) := by
  have := (exp_isBigO_atBot c).mul (hE (a + ‖c‖) (by positivity))
  refine this.congr_right fun x => ?_
  rw [← Real.exp_add]; ring_nf

/-- If `D(k) = 0`, the Jost solution is outgoing. -/
theorem isOutgoing_jost {k : ℂ} (hk : k ≠ 0) (h : fredholmD pot k = 0) :
    IsOutgoing pot k fun x : ℝ => cexp (I * k * x) * jost (I * k) x := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  obtain ⟨h1, h2⟩ := jost_solution hk
  obtain ⟨β, E, hE, hEO⟩ := jost_atBot hk
  refine ⟨h1, h2, 1, β, fun a ha => ⟨?_, ?_⟩⟩
  · refine (jost_sub_one_isBigO hl ha).congr_left fun x => ?_
    have : cexp (I * k * x) * cexp (-I * k * x) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (-jost (I * k) x) * this
  · refine (mul_exp_isBigO_atBot (2 * (I * k)) hEO ha).congr_left fun x => ?_
    have e1 : cexp (I * k * x) * cexp (I * k * x) = cexp (2 * (I * k) * x) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : cexp (2 * (I * k) * x) * cexp (-(2 * (I * k)) * x) = 1 := by
      rw [← Complex.exp_add]; simp
    beta_reduce
    rw [hE x, h]
    linear_combination (-(β * cexp (-(2 * (I * k)) * x) + E x)) * e1 - β * e2

theorem jost_ne_zero {l : ℂ} (hl : l ≠ 0) : ∃ x, jost l x ≠ 0 := by
  by_contra! h
  have ht : Tendsto (fun x : ℝ => Real.exp (-1 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h1 := (jost_sub_one_isBigO hl one_pos).trans_tendsto ht
  simp only [h, zero_sub] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  simp at this

/-- A continuous function with exponential bounds at `±∞` has a global exponential bound. -/
theorem exists_exp_bound {u : ℝ → ℂ} (hu : Continuous u) {b : ℝ} (hb : 0 ≤ b)
    (h1 : u =O[atTop] fun x => Real.exp (b * |x|)) (h2 : u =O[atBot] fun x => Real.exp (b * |x|)) :
    ∃ C, ∀ x, ‖u x‖ ≤ C * Real.exp (b * |x|) := by
  obtain ⟨C1, h1⟩ := h1.bound
  obtain ⟨C2, h2⟩ := h2.bound
  obtain ⟨R1, h1⟩ := eventually_atTop.1 h1
  obtain ⟨R2, h2⟩ := eventually_atBot.1 h2
  obtain ⟨C3, h3⟩ :=
    (isCompact_Icc (a := R2) (b := R1)).exists_bound_of_continuousOn hu.continuousOn
  refine ⟨|C1| + |C2| + |C3|, fun x => ?_⟩
  have he : 1 ≤ Real.exp (b * |x|) := Real.one_le_exp (by positivity)
  have a1 := abs_nonneg C1
  have a2 := abs_nonneg C2
  have a3 := abs_nonneg C3
  rcases le_total R1 x with hx | hx
  · have := h1 x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
    exact this.trans (by gcongr; linarith [le_abs_self C1])
  rcases le_total x R2 with hx' | hx'
  · have := h2 x hx'
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at this
    exact this.trans (by gcongr; linarith [le_abs_self C2])
  · have := h3 x ⟨hx', hx⟩
    nlinarith [le_abs_self C3]

theorem const_of_hasDerivAt_zero {g : ℝ → ℂ} (h : ∀ x, HasDerivAt g 0 x) : ∃ c, ∀ x, g x = c :=
  ⟨g 0, fun x => is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) x 0⟩

/-- A solution of `d'' + 2λ d' = 0` is `α + γ e^{-2λx}`. -/
theorem solve_free {l : ℂ} (hl : l ≠ 0) {d d1 : ℝ → ℂ} (h0 : ∀ x, HasDerivAt d (d1 x) x)
    (h1 : ∀ x, HasDerivAt d1 (-(2 * l) * d1 x) x) :
    ∃ α γ : ℂ, ∀ x : ℝ, d x = α + γ * cexp (-(2 * l) * x) := by
  obtain ⟨c, hc⟩ := const_of_hasDerivAt_zero (g := fun x : ℝ => cexp (2 * l * x) * d1 x) fun x =>
    ((hasDerivAt_cexp_mul (2 * l) x).mul (h1 x)).congr_deriv (by ring)
  have hd1 : ∀ x : ℝ, d1 x = c * cexp (-(2 * l) * x) := by
    intro x
    have : cexp (2 * l * x) * cexp (-(2 * l) * x) = 1 := by rw [← Complex.exp_add]; simp
    rw [← hc x]
    linear_combination (-d1 x) * this
  obtain ⟨α, hα⟩ := const_of_hasDerivAt_zero
    (g := fun x : ℝ => d x + c / (2 * l) * cexp (-(2 * l) * x)) fun x =>
    ((h0 x).add ((hasDerivAt_cexp_mul (-(2 * l)) x).const_mul (c / (2 * l)))).congr_deriv (by
      rw [hd1 x]; field_simp; ring)
  exact ⟨α, -(c / (2 * l)), fun x => by rw [← hα x]; ring⟩

/-- An outgoing solution is a multiple of the Jost solution at `+∞`. -/
theorem outgoing_eq_jost {k : ℂ} (hk : k ≠ 0) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ x : ℝ, -deriv (deriv f) x + (pot x : ℂ) * f x = k ^ 2 * f x) {cp cm : ℂ}
    (hp : ∀ a : ℝ, 0 < a →
      (fun x : ℝ => f x * cexp (-I * k * x) - cp) =O[atTop] fun x => Real.exp (-a * x))
    (hm : (fun x : ℝ => f x * cexp (I * k * x) - cm) =O[atBot] fun x => Real.exp (1 * x)) (x : ℝ) :
    f x * cexp (-I * k * x) = cp * jost (I * k) x := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  have hlk : (I * k) ^ 2 = -k ^ 2 := by linear_combination k ^ 2 * I_sq
  simp only [show ∀ x : ℝ, -I * k * x = -(I * k) * x from fun x => by ring] at hp ⊢
  set l := I * k
  set u : ℝ → ℂ := fun x => f x * cexp (-l * x) with hu
  set u1 : ℝ → ℂ := fun x => (deriv f x - l * f x) * cexp (-l * x) with hu1
  have hf1 : ContDiff ℝ 1 (deriv f) := by
    have := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := 1) (f := f)).1
      (by rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact hf)
    exact this.2.2
  have d0 : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by norm_num) x).hasDerivAt
  have d1 : ∀ x, HasDerivAt (deriv f) ((l ^ 2 + pot x) * f x) x := fun x =>
    (hf1.differentiable (by norm_num) x).hasDerivAt.congr_deriv (by
      rw [hlk]; linear_combination -hode x)
  have du : ∀ x, HasDerivAt u (u1 x) x := fun x =>
    ((d0 x).mul (hasDerivAt_cexp_mul (-l) x)).congr_deriv (by simp only [hu1]; ring)
  have du1 : ∀ x, HasDerivAt u1 (-(2 * l) * u1 x + (pot x : ℂ) * u x) x := fun x =>
    (((d1 x).sub ((d0 x).const_mul l)).mul (hasDerivAt_cexp_mul (-l) x)).congr_deriv (by
      simp only [hu1, hu, Pi.sub_apply]; ring)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (du x).continuousAt
  have hexp : ∀ {b : ℝ}, 0 ≤ b → ∀ {F : Filter ℝ},
      (fun _ : ℝ => (1 : ℝ)) =O[F] fun x => Real.exp (b * |x|) := fun hb F =>
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by
      rw [norm_one, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.one_le_exp (by positivity))
  set b := ‖-(2 * l)‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have ht1 : (fun x : ℝ => Real.exp (-1 * x)) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
    exact Real.exp_le_one_iff.2 (by linarith)
  have ht2 : (fun x : ℝ => Real.exp (1 * x)) =O[atBot] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, mul_one]
    exact Real.exp_le_one_iff.2 (by linarith)
  have hc1 : ∀ (c : ℂ) (F : Filter ℝ), (fun _ : ℝ => c) =O[F] fun _ => (1 : ℝ) := fun c F =>
    isBigO_const_const c one_ne_zero F
  have b1 : u =O[atTop] fun x => Real.exp (b * |x|) := by
    refine IsBigO.trans ?_ (hexp hb0)
    refine (((hp 1 one_pos).trans ht1).add (hc1 cp _)).congr_left fun x => ?_
    simp only [hu]; ring
  have b2 : u =O[atBot] fun x => Real.exp (b * |x|) := by
    have h1 : (fun x : ℝ => f x * cexp (l * x)) =O[atBot] fun _ => (1 : ℝ) :=
      ((hm.trans ht2).add (hc1 cm _)).congr_left fun x => by ring
    have h2 : (fun x : ℝ => cexp (-(2 * l) * x)) =O[atBot] fun x => Real.exp (b * |x|) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun x => by
        rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact norm_cexp_mul_le _ _)
    refine (h1.mul h2).congr (fun x => ?_) fun x => one_mul _
    rw [mul_assoc, ← Complex.exp_add]
    simp only [hu]; ring_nf
  obtain ⟨C, hC⟩ := exists_exp_bound huc hb0 b1 b2
  obtain ⟨α, γ, hd⟩ := solve_free hl (d := fun x => u x - volt l u x)
    (d1 := fun x => u1 x - voltD l u x) (fun x => (du x).sub (hasDerivAt_volt hl huc hC x))
    fun x => ((du1 x).sub (hasDerivAt_voltD l huc hC x)).congr_deriv (by ring)
  have hz := const_exp_eq_zero (A := α - cp) (B := γ) (c := -(2 * l)) (by simpa using hl)
    fun a ha => ((hp a ha).sub (volt_isBigO l huc hC ha)).congr_left fun x => by
      have := hd x
      simp only [hu] at this ⊢
      linear_combination this
  refine eq_mul_jost hl huc hC (fun x => ?_) x
  have := hd x
  rw [hz.2, sub_eq_zero.1 hz.1] at this
  linear_combination this

/-- The zeros of `D` in terms of outgoing solutions. -/
theorem fredholmD_eq_zero_iff_outgoing' (k : ℂ) (hk : k ≠ 0) :
    fredholmD pot k = 0 ↔ ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsOutgoing pot k f := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  constructor
  · intro h
    refine ⟨_, fun h0 => ?_, isOutgoing_jost hk h⟩
    obtain ⟨x, hx⟩ := jost_ne_zero hl
    exact mul_ne_zero (Complex.exp_ne_zero _) hx (congrFun h0 x)
  · rintro ⟨f, hf0, hf, hode, cp, cm, hO⟩
    have hJ := outgoing_eq_jost hk hf hode (fun a ha => (hO a ha).1) (hO 1 one_pos).2
    have hfx : ∀ x, f x = cp * jost (I * k) x * cexp (I * k * x) := by
      intro x
      have : cexp (I * k * x) * cexp (-I * k * x) = 1 := by rw [← Complex.exp_add]; simp
      rw [← hJ x]; linear_combination (-f x) * this
    have hcp : cp ≠ 0 := by
      rintro rfl
      exact hf0 (funext fun x => by rw [hfx x]; simp)
    obtain ⟨β, E, hE, hEO⟩ := jost_atBot hk
    -- on `(-∞, 0]`, reflected
    have key : ∀ a : ℝ, 0 < a → (fun x : ℝ => cp * fredholmD pot k + (cp * β - cm) *
        cexp (-(2 * (I * k)) * x)) =O[atBot] fun x => Real.exp (a * x) := by
      intro a ha
      have h1 := mul_exp_isBigO_atBot (-(2 * (I * k))) (fun a ha => (hO a ha).2) ha
      refine (h1.sub ((hEO a ha).const_mul_left cp)).congr_left fun x => ?_
      have e : cexp (-(2 * (I * k)) * x) * (cexp (I * k * x) * cexp (I * k * x)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; ring_nf
      rw [hfx x, hE x]
      linear_combination
        cp * (fredholmD pot k + β * cexp (-(2 * (I * k)) * x) + E x) * e
    have hz := const_exp_eq_zero (A := cp * fredholmD pot k) (B := cp * β - cm)
      (c := 2 * (I * k)) (by simpa using hk) fun a ha => by
        refine ((key a ha).comp_tendsto tendsto_neg_atTop_atBot).congr (fun x => ?_) fun x => ?_
        · simp
        · simp
    exact (mul_eq_zero.1 hz.1).resolve_left hcp

end Froese
