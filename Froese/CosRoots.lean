module

public import Froese.CosEquation

/-!
# The large zeros of `G`

For `n ≥ N` there are exactly two zeros `cosRoot n s`, `s : Bool`, of `G` near `z_n`; they are
simple, and every zero with large real part is one of them.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set

namespace Froese

/-- The sign `±1`. -/
def sgn (s : Bool) : ℂ := if s then 1 else -1

theorem sgn_sq (s : Bool) : sgn s ^ 2 = 1 := by cases s <;> simp [sgn]

theorem sgn_injective : Function.Injective sgn := by
  intro s t h
  cases s <;> cases t <;> simp_all [sgn] <;> norm_num [Complex.ext_iff] at h

theorem norm_sgn (s : Bool) : ‖sgn s‖ = 1 := by cases s <;> simp [sgn]

/-- `A₀⁻¹ e^{-z_n}`. -/
def cosQ (n : ℤ) : ℝ := ampA⁻¹ * Real.exp (-cosZ n)

theorem cosQ_pos (n : ℤ) : 0 < cosQ n := by have := ampA_pos; unfold cosQ; positivity

theorem cosG_shift' (n : ℤ) (w : ℂ) : cosG (cosZ n + w) = 1 + (locH w / cosQ n) ^ 2 := by
  have h : (ampA : ℂ) ≠ 0 := by exact_mod_cast ampA_pos.ne'
  have h2 : (Real.exp (2 * cosZ n) : ℂ) * (Real.exp (-cosZ n) : ℂ) ^ 2 = 1 := by
    rw [← ofReal_pow, ← Real.exp_natCast_mul, ← ofReal_mul, ← Real.exp_add]; simp
  have h3 : (Real.exp (-cosZ n) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [cosG_shift, cosQ]
  push_cast at h2 h3 ⊢
  field_simp
  linear_combination ampA ^ 2 * locH w ^ 2 * h2

theorem cosG_shift_eq_zero (n : ℤ) (w : ℂ) :
    cosG (cosZ n + w) = 0 ↔ ∃ s, locH w = sgn s * I * cosQ n := by
  have hq : (cosQ n : ℂ) ≠ 0 := by exact_mod_cast (cosQ_pos n).ne'
  rw [cosG_shift']
  constructor
  · intro h
    have h1 : (locH w / cosQ n - I) * (locH w / cosQ n + I) = 0 := by
      linear_combination h - I_sq
    rcases mul_eq_zero.1 h1 with h2 | h2
    · refine ⟨true, ?_⟩
      have : locH w / cosQ n = I := by linear_combination h2
      rw [div_eq_iff hq] at this; simpa [sgn] using this
    · refine ⟨false, ?_⟩
      have : locH w / cosQ n = -I := by linear_combination h2
      rw [div_eq_iff hq] at this; simpa [sgn] using this
  · rintro ⟨s, hs⟩
    rw [hs, mul_div_assoc, div_self hq, mul_one, mul_pow, sgn_sq, I_sq]; ring

theorem cosZ_sub (n m : ℤ) : cosZ n - cosZ m = Real.pi / 2 * (n - m) := by unfold cosZ; ring

theorem cosZ_mono {n m : ℤ} (h : n ≤ m) : cosZ n ≤ cosZ m := by
  have h1 := cosZ_sub m n
  have : (n : ℝ) ≤ m := by exact_mod_cast h
  nlinarith [Real.pi_pos]

/-- For every `z` there is `n` with `|Re z - z_n| ≤ π/4`. -/
theorem exists_near_cosZ (x : ℝ) : ∃ n : ℤ, |x - cosZ n| ≤ Real.pi / 4 := by
  set y := (2 * x + gam) / Real.pi - 1 / 2
  refine ⟨round y, ?_⟩
  have h := abs_sub_round y
  have e : x - cosZ (round y) = Real.pi / 2 * (y - round y) := by
    simp only [cosZ, y]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  nlinarith [Real.pi_pos]

theorem norm_cos_eq_norm_sin (n : ℤ) (w : ℂ) :
    ‖Complex.cos (2 * (cosZ n + w) + gam)‖ = ‖Complex.sin (2 * w)‖ := by
  have h1 : 2 * ((cosZ n : ℂ) + w) + gam = 2 * w + n * Real.pi + Real.pi / 2 := by
    rw [cosZ]; push_cast; ring
  have h4 := Complex.sin_sq_add_cos_sq (n * Real.pi)
  rw [Complex.sin_int_mul_pi] at h4
  have h2 : Complex.cos (2 * ((cosZ n : ℂ) + w) + gam) ^ 2 = Complex.sin (2 * w) ^ 2 := by
    rw [h1, Complex.cos_add_pi_div_two, Complex.sin_add, Complex.sin_int_mul_pi]
    linear_combination Complex.sin (2 * w) ^ 2 * h4
  have h3 := congrArg norm h2
  rw [norm_pow, norm_pow] at h3
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-- At a zero of `G`, `|cos(2z + γ)| = A₀⁻¹ e^{-Re z}`. -/
theorem norm_cos_of_zero {z : ℂ} (h : cosG z = 0) :
    ‖Complex.cos (2 * z + gam)‖ = ampA⁻¹ * Real.exp (-z.re) := by
  have hA := ampA_pos
  have h1 : (ampA * cexp z * Complex.cos (2 * z + gam)) ^ 2 = -1 := by
    have h2 : cexp (2 * z) = cexp z ^ 2 := by rw [← Complex.exp_natCast_mul]; push_cast; ring_nf
    rw [cosG, h2] at h
    linear_combination h
  have h3 := congrArg norm h1
  rw [norm_pow, norm_neg, norm_one, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hA.le,
    Complex.norm_exp] at h3
  have h4 : ampA * Real.exp z.re * ‖Complex.cos (2 * z + gam)‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h3
  rw [Real.exp_neg]
  have := Real.exp_pos z.re
  field_simp
  linarith

theorem exists_threshold {η : ℝ} (hη : 0 < η) :
    ∃ X : ℝ, ∀ x, X ≤ x → ampA⁻¹ * Real.exp (-x) < η := by
  have h : Tendsto (fun x : ℝ => ampA⁻¹ * Real.exp (-x)) atTop (𝓝 (ampA⁻¹ * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul _
  rw [mul_zero] at h
  exact eventually_atTop.1 (h.eventually (gt_mem_nhds hη))

/-- The large zeros of `G`. -/
theorem cosG_roots : ∃ (N : ℤ) (X : ℝ) (root : ℤ → Bool → ℂ), 1 ≤ X ∧
    (∀ n s, N ≤ n → cosG (root n s) = 0 ∧ ‖root n s - cosZ n‖ < 1 / 10 ∧
      analyticOrderAt cosG (root n s) = 1) ∧
    (∀ n s m t, N ≤ n → N ≤ m → root n s = root m t → n = m ∧ s = t) ∧
    ∀ z : ℂ, X ≤ z.re → cosG z = 0 → ∃ n s, N ≤ n ∧ z = root n s := by
  obtain ⟨ρ, δ, hρ, hρ1, hδ, hinj, hsurj, hder⟩ := locH_local
  obtain ⟨X1, hX1⟩ := exists_threshold hδ
  obtain ⟨X2, hX2⟩ := exists_threshold hρ
  obtain ⟨N, hN⟩ : ∃ N : ℤ, X1 ≤ cosZ N := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((2 * X1 + gam) / Real.pi)
    refine ⟨N, ?_⟩
    rw [div_le_iff₀ Real.pi_pos] at hN
    rw [cosZ]; push_cast
    nlinarith [Real.pi_pos]
  have hq : ∀ n, N ≤ n → ∀ s, ‖sgn s * I * cosQ n‖ < δ := by
    intro n hn s
    rw [norm_mul, norm_mul, norm_sgn, norm_I, one_mul, one_mul, norm_real,
      Real.norm_of_nonneg (cosQ_pos n).le]
    exact hX1 _ (hN.trans (cosZ_mono hn))
  choose! W hW using fun (p : ℤ × Bool) (hp : N ≤ p.1) => hsurj _ (hq p.1 hp p.2)
  refine ⟨N, max 1 (max X2 (cosZ N + 1)), fun n s => cosZ n + W (n, s), le_max_left _ _, ?_, ?_, ?_⟩
  · intro n s hn
    obtain ⟨h1, h2⟩ := hW (n, s) hn
    have hz : cosG (cosZ n + W (n, s)) = 0 := (cosG_shift_eq_zero n _).2 ⟨s, h2⟩
    refine ⟨hz, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact (mem_ball_zero_iff.1 h1).trans_le hρ1
    · refine (differentiable_cosG.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz ?_
      have hd : HasDerivAt (fun w => cosG (cosZ n + w)) (2 * (locH (W (n, s)) / cosQ n) *
          (deriv locH (W (n, s)) / cosQ n)) (W (n, s)) := by
        rw [show (fun w => cosG (cosZ n + w)) = _ from funext (cosG_shift' n)]
        have := (((hasStrictDerivAt_locH
          (W (n, s))).hasDerivAt.differentiableAt.hasDerivAt.div_const
          (cosQ n : ℂ)).pow 2).const_add 1
        exact this.congr_deriv (by push_cast; ring)
      have h3 : deriv cosG (cosZ n + W (n, s)) = 2 * (locH (W (n, s)) / cosQ n) *
          (deriv locH (W (n, s)) / cosQ n) := by
        rw [← hd.deriv, deriv_comp_const_add]
      have hq0 : (cosQ n : ℂ) ≠ 0 := by exact_mod_cast (cosQ_pos n).ne'
      have hs0 : sgn s ≠ 0 := norm_pos_iff.1 (by rw [norm_sgn]; norm_num)
      rw [h3, h2]
      have := hder _ h1
      simp [hq0, hs0, this]
  · intro n s m t hn hm h
    obtain ⟨h1, h2⟩ := hW (n, s) hn
    obtain ⟨h3, h4⟩ := hW (m, t) hm
    have hnm : n = m := by
      by_contra hne
      have h5 : (cosZ n : ℂ) - cosZ m = W (m, t) - W (n, s) := by linear_combination h
      have h6 := norm_sub_le (W (m, t)) (W (n, s))
      rw [← h5, ← ofReal_sub, norm_real, Real.norm_eq_abs, cosZ_sub, abs_mul,
        abs_of_pos (by positivity)] at h6
      have h7 : (1 : ℝ) ≤ |(n : ℝ) - m| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h8 := mem_ball_zero_iff.1 h1
      have h9 := mem_ball_zero_iff.1 h3
      nlinarith [Real.pi_gt_three]
    subst hnm
    refine ⟨rfl, ?_⟩
    have h5 : W (n, s) = W (n, t) := add_left_cancel h
    rw [h5, h4] at h2
    have hq0 : (cosQ n : ℂ) ≠ 0 := by exact_mod_cast (cosQ_pos n).ne'
    exact (sgn_injective (mul_right_cancel₀ I_ne_zero (mul_right_cancel₀ hq0 h2))).symm
  · intro z hz h0
    have hz2 : X2 ≤ z.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hz
    have hz3 : cosZ N + 1 ≤ z.re := ((le_max_right _ _).trans (le_max_right _ _)).trans hz
    obtain ⟨n, hn⟩ := exists_near_cosZ z.re
    set w := z - cosZ n with hw
    have hzw : z = cosZ n + w := by rw [hw]; ring
    have h1 : ‖Complex.sin (2 * w)‖ < ρ := by
      rw [← norm_cos_eq_norm_sin n w, ← hzw, norm_cos_of_zero h0]
      exact hX2 _ hz2
    have hwρ : ‖w‖ < ρ := (norm_le_norm_sin (by simpa [hw] using hn)).trans_lt h1
    have hnN : N ≤ n := by
      by_contra hlt
      have h2 := cosZ_mono (not_le.1 hlt).le
      have h3 : z.re - cosZ n = w.re := by simp [hw]
      have h4 := (le_abs_self _).trans (abs_re_le_norm w)
      linarith
    rw [hzw] at h0
    obtain ⟨s, hs⟩ := (cosG_shift_eq_zero n w).1 h0
    obtain ⟨h2, h3⟩ := hW (n, s) hnN
    refine ⟨n, s, hnN, ?_⟩
    rw [hzw, hinj (mem_ball_zero_iff.2 hwρ) h2 (hs.trans h3.symm)]

end Froese
