module

public import Froese.QuadraticAsymptotics
public import Froese.DetAnalytic

/-!
# Asymptotics of the Fredholm determinant (Theorem 1.2)
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

theorem norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖cexp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    simpa using neg_le_abs w.im
  have h2 : ‖cexp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2
    simpa using le_abs_self w.im
  linarith

/-- `∫ e^{2λx} V(x) dx = V̂(2k)`. -/
def bornF (l : ℂ) : ℂ := ∫ x : ℝ, cexp (2 * l * x) * (pot x : ℂ)

theorem norm_bornF_le (l : ℂ) :
    ‖bornF l‖ ≤ ampA * Real.exp ((l.re ^ 2 - l.im ^ 2 + 4 * |l.re * l.im|) / 5) := by
  have h : bornF l = fourierC pot (2 * I * l) := by
    unfold bornF fourierC
    congr 1; ext x
    have : -I * (2 * I * l) * (x : ℂ) = 2 * l * x := by linear_combination (-2 * l * x) * I_sq
    rw [this]
  have h1 : -(2 * I * l) ^ 2 / 20 = ((1 / 5 : ℝ) : ℂ) * l ^ 2 := by
    push_cast; linear_combination (-l ^ 2 / 5) * I_sq
  have h2 : ((2 * I * l) ^ 2 / 10 - gam).im = -(4 * (l.re * l.im)) / 5 := by
    have : (2 * I * l) ^ 2 / 10 = ((-2 / 5 : ℝ) : ℂ) * l ^ 2 := by
      push_cast; linear_combination (2 * l ^ 2 / 5) * I_sq
    rw [this, sub_im, im_ofReal_mul]; simp [sq, mul_im]; ring
  rw [h, fourierC_pot, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ampA_pos.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ampA_pos.le
  refine (mul_le_mul_of_nonneg_left (norm_cos_le _) (norm_nonneg _)).trans ?_
  rw [h2, h1, Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [re_ofReal_mul, abs_div, abs_neg, abs_mul]
  simp only [sq, mul_re, Nat.abs_ofNat]
  apply le_of_eq; ring

theorem norm_exp_half_sq (l : ℂ) :
    ‖cexp (l ^ 2 / 2)‖ = Real.exp ((l.re ^ 2 - l.im ^ 2) / 2) := by
  have : l ^ 2 / 2 = ((1 / 2 : ℝ) : ℂ) * l ^ 2 := by push_cast; ring
  rw [Complex.norm_exp, this, re_ofReal_mul]
  congr 1; simp [sq, mul_re]; ring

/-- The gap between the exponents, formula (3.1). -/
theorem exponent_gap {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 3) :
    ∃ q : ℝ, 0 < q ∧ ∀ l : ℂ, 0 < l.re → |l.im| ≤ t * l.re →
      Real.exp ((l.re ^ 2 - l.im ^ 2 + 4 * |l.re * l.im|) / 5) ≤
        ‖cexp (l ^ 2 / 2)‖ * Real.exp (-(q * l.re ^ 2)) ∧
      Real.exp ((l.re ^ 2 - l.im ^ 2 + 4 * |l.re * l.im|) / 10) ≤
        ‖cexp (l ^ 2 / 2)‖ * Real.exp (-(q * l.re ^ 2)) ∧
      Real.exp (l.re ^ 2 / 3) ≤ ‖cexp (l ^ 2 / 2)‖ * Real.exp (-(q * l.re ^ 2)) ∧
      1 ≤ ‖cexp (l ^ 2 / 2)‖ ^ 2 * Real.exp (-(q * l.re ^ 2)) := by
  set q := min ((1 - 3 * t) * (3 + t) / 10) (1 / 9)
  have q1 : q ≤ (1 - 3 * t) * (3 + t) / 10 := min_le_left _ _
  have q2 : q ≤ 1 / 9 := min_le_right _ _
  have hq : 0 < q := lt_min (by have : 0 < 1 - 3 * t := by linarith
                                positivity) (by norm_num)
  refine ⟨q, hq, fun l hl him => ?_⟩
  have hs : 0 < l.re ^ 2 := by positivity
  have h1 : l.im ^ 2 ≤ t ^ 2 * l.re ^ 2 := by
    rw [← sq_abs l.im, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have h2 : |l.re * l.im| ≤ t * l.re ^ 2 := by
    rw [abs_mul, abs_of_pos hl]; nlinarith
  have h3 := mul_le_mul_of_nonneg_right q1 hs.le
  have h4 := mul_le_mul_of_nonneg_right q2 hs.le
  have h5 : t ^ 2 * l.re ^ 2 ≤ 1 / 9 * l.re ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hs.le; nlinarith
  have h6 : 0 ≤ |l.re * l.im| := abs_nonneg _
  rw [norm_exp_half_sq, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_exp.2 ?_, Real.exp_le_exp.2 ?_, Real.one_le_exp ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · push_cast; nlinarith

theorem exp_decay {q : ℝ} (hq : 0 < q) : ∃ P : ℝ, 0 ≤ P ∧ ∀ r s : ℝ, 1 ≤ r → 3 / 4 * r ≤ s →
    Real.exp (-(q * s ^ 2)) ≤ P / r ^ 7 := by
  refine ⟨24 / (q * (9 / 16)) ^ 4, by positivity, fun r s hr hs => ?_⟩
  have h1 : q * (9 / 16) * r ^ 2 ≤ q * s ^ 2 := by
    have : (3 / 4 * r) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    nlinarith
  have h2 := Real.pow_div_factorial_le_exp (q * (9 / 16) * r ^ 2) (by positivity) 4
  have h3 : r ^ 7 ≤ r ^ 8 := pow_le_pow_right₀ hr (by norm_num)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  refine le_trans ?_ (h2.trans (Real.exp_le_exp.2 h1))
  rw [inv_div, div_div_eq_mul_div]
  have : (q * (9 / 16) * r ^ 2) ^ 4 / (Nat.factorial 4) = r ^ 8 * (q * (9 / 16)) ^ 4 / 24 := by
    norm_num [Nat.factorial]; ring
  rw [this]
  gcongr

/-- `D(-k) = 1 + O(1/|k|)`. -/
theorem detM_bound : ∃ a : ℝ, 0 ≤ a ∧ ∀ l : ℂ, 0 ≤ l.re → 1 ≤ ‖l‖ → ‖detM l - 1‖ ≤ a / ‖l‖ := by
  refine ⟨jostK 0 * potI 0, mul_nonneg (jostK_pos 0).le (potI_nonneg 0), fun l hl h1 => ?_⟩
  have h0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  have hr : 0 < ‖l‖ := by linarith
  have h2 : ‖∫ y, (pot y : ℂ) * jostL l y‖ ≤ 2 * jostK 0 * potI 0 := by
    rw [potI, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_pot_exp 0).const_mul _)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one, mul_comm]
    gcongr
    exact norm_jostL_le hl h1 y
  rw [detM, add_sub_cancel_left, norm_mul, norm_div, norm_one, norm_mul, norm_ofNat,
    div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hr]
  nlinarith

theorem rootHalfPi_ne_zero : rootHalfPi ≠ 0 := by
  intro h
  have := rootHalfPi_sq
  rw [h] at this
  have h2 : (Real.pi / 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.pi / 2 ≠ 0)
  exact h2 (by simpa using this.symm)

theorem norm_le_of_sector {l : ℂ} {t : ℝ} (ht' : t < 1 / 3) (hl : 0 < l.re)
    (him : |l.im| ≤ t * l.re) : 3 / 4 * ‖l‖ ≤ l.re := by
  have h1 := Complex.norm_le_abs_re_add_abs_im l
  rw [abs_of_pos hl] at h1
  nlinarith

theorem norm_bornR_le' {l : ℂ} (hl : 0 ≤ l.re) (h1 : 1 ≤ ‖l‖) :
    ‖bornR l‖ ≤ 2 * jostK 0 * √Real.pi ^ 3 * Real.exp (l.re ^ 2 / 3) := by
  have hK := (jostK_pos 0).le
  calc _ ≤ 2 * jostK 0 * bornI l.re ^ 3 := norm_bornR_le hl h1
    _ ≤ 2 * jostK 0 * (√Real.pi * Real.exp (l.re ^ 2 / 9)) ^ 3 := by
        gcongr
        · exact bornI_nonneg _
        · exact bornI_le _
    _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf

theorem inv_cube_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : 3 / 4 * r ≤ s) :
    1 / s ^ 3 ≤ 3 / r ^ 3 := by
  have h1 : (3 / 4 * r) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ r ^ 3 := by positivity
  nlinarith

/-- The difference between `B̃(k)` and its main term. -/
theorem ampB_sub_main {l : ℂ} (hl : 0 ≤ l.re) (hr : 1 ≤ ‖l‖) :
    ampB l - -(rootHalfPi * cexp (l ^ 2 / 2) / (10 * l ^ 2)) = detM l * bornF l -
      detM l / (2 * l) * (bornS l - rootHalfPi * cexp (l ^ 2 / 2) / (5 * l)) +
      (detM l - 1) * -(rootHalfPi * cexp (l ^ 2 / 2) / (10 * l ^ 2)) +
      bornR l / (4 * l ^ 2) := by
  have h0 : l ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [ampB_eq hl hr, bornF]
  field_simp
  ring

/-- The asymptotics of `B̃(k)`: the quadratic term dominates. -/
theorem ampB_asymptotics {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 3) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ l : ℂ, 0 < l.re → |l.im| ≤ t * l.re → R ≤ ‖l‖ →
      ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖l‖ ∧
        ampB l = -(rootHalfPi * cexp (l ^ 2 / 2) / (10 * l ^ 2)) * (1 + ρ) := by
  obtain ⟨a, ha, hD⟩ := detM_bound
  obtain ⟨K, hK, hS⟩ := bornS_asymptotics
  obtain ⟨q, hq, hgap⟩ := exponent_gap ht ht'
  obtain ⟨P, hP, hdec⟩ := exp_decay hq
  have hA := ampA_pos.le
  set c := ‖rootHalfPi‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 rootHalfPi_ne_zero
  set K' := 2 * jostK 0 * √Real.pi ^ 3
  have hK' : 0 ≤ K' := by have := jostK_pos 0; positivity
  set C1 := 2 * ampA * P + K * (3 + P) + a * c / 10 + K' * P with hC1
  have hC1' : 0 ≤ C1 := by positivity
  refine ⟨10 * C1 / c, 1 + a, by positivity, by linarith, fun l hl him hR => ?_⟩
  have hr : 1 ≤ ‖l‖ := by linarith
  have hr0 : 0 < ‖l‖ := by linarith
  have h0 : l ≠ 0 := norm_pos_iff.1 hr0
  have hsec := norm_le_of_sector ht' hl him
  have hdet := hD l hl.le hr
  have hdet2 : ‖detM l‖ ≤ 2 := by
    have h1 : a / ‖l‖ ≤ 1 := (div_le_one hr0).2 (by linarith)
    have h2 := norm_add_le (detM l - 1) 1
    rw [sub_add_cancel, norm_one] at h2
    linarith
  obtain ⟨g1, g2, g3, -⟩ := hgap l hl him
  have hd := hdec ‖l‖ l.re hr hsec
  have hS' := hS l hl (him.trans (by nlinarith))
  have hF := norm_bornF_le l
  have hRR := norm_bornR_le' hl.le hr
  set E := cexp (l ^ 2 / 2) with hE
  have hE0 : 0 < ‖E‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  set r := ‖l‖ with hrdef
  set d := Real.exp (-(q * l.re ^ 2))
  have hd3 : d ≤ P / r ^ 3 := hd.trans (by gcongr; norm_num)
  have hs3 : 1 / l.re ^ 3 ≤ 3 / r ^ 3 := inv_cube_le hr0 hl hsec
  set M := -(rootHalfPi * E / (10 * l ^ 2)) with hM
  have hMn : ‖M‖ = c * ‖E‖ / (10 * r ^ 2) := by
    rw [hM, norm_neg, norm_div, norm_mul, norm_mul, norm_pow, norm_ofNat]
  have hM0 : M ≠ 0 := norm_pos_iff.1 (by rw [hMn]; positivity)
  have b1 : ‖detM l * bornF l‖ ≤ 2 * ampA * P * (‖E‖ / r ^ 3) := by
    rw [norm_mul]
    calc _ ≤ 2 * (ampA * (‖E‖ * (P / r ^ 3))) := by
          gcongr
          exact hF.trans (by gcongr; exact g1.trans (by gcongr))
      _ = _ := by ring
  have b2 : ‖detM l / (2 * l) * (bornS l - rootHalfPi * E / (5 * l))‖ ≤
      K * (3 + P) * (‖E‖ / r ^ 3) := by
    rw [norm_mul, norm_div, norm_mul, norm_ofNat]
    calc _ ≤ 2 / (2 * r) * (K * (‖E‖ * (3 / r ^ 3) + ‖E‖ * (P / r ^ 3))) := by
          gcongr
          refine hS'.trans ?_
          gcongr
          · rw [div_eq_mul_one_div]; gcongr
          · exact g2.trans (by gcongr)
      _ = 1 / r * (K * (3 + P) * (‖E‖ / r ^ 3)) := by field_simp
      _ ≤ 1 * (K * (3 + P) * (‖E‖ / r ^ 3)) := by
          gcongr; exact (div_le_one hr0).2 hr
      _ = _ := one_mul _
  have b3 : ‖(detM l - 1) * M‖ ≤ a * c / 10 * (‖E‖ / r ^ 3) := by
    rw [norm_mul, hMn]
    calc _ ≤ a / r * (c * ‖E‖ / (10 * r ^ 2)) := by gcongr
      _ = _ := by field_simp
  have b4 : ‖bornR l / (4 * l ^ 2)‖ ≤ K' * P * (‖E‖ / r ^ 3) := by
    rw [norm_div, norm_mul, norm_pow, norm_ofNat]
    calc _ ≤ K' * (‖E‖ * (P / r ^ 3)) / 1 := by
          gcongr
          · exact hRR.trans (by gcongr; exact g3.trans (by gcongr))
          · nlinarith
      _ = _ := by ring
  have hdiff := ampB_sub_main hl.le hr
  rw [← hE, ← hM] at hdiff
  have hfin : ‖ampB l - M‖ ≤ C1 * (‖E‖ / r ^ 3) := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans (le_of_eq ?_))
    rw [hC1]; ring
  refine ⟨(ampB l - M) / M, ?_, ?_⟩
  · rw [norm_div, hMn, div_le_iff₀ (by positivity)]
    refine hfin.trans (le_of_eq ?_)
    field_simp
  · field_simp
    ring

/-- Theorem 1.2 in terms of `λ = ik`. -/
theorem fredholmD_asymptotics_aux {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 3) :
    ∃ C R : ℝ, 1 ≤ R ∧ ∀ k : ℂ, 0 < (I * k).re → |(I * k).im| ≤ t * (I * k).re → R ≤ ‖k‖ →
      ‖fredholmD pot k / (Real.pi / (800 * k ^ 6) * cexp (-k ^ 2)) - 1‖ ≤ C / ‖k‖ := by
  obtain ⟨a, ha, hD⟩ := detM_bound
  obtain ⟨C, R, hC, hR, hB⟩ := ampB_asymptotics ht ht'
  obtain ⟨q, hq, hgap⟩ := exponent_gap ht ht'
  obtain ⟨P, hP, hdec⟩ := exp_decay hq
  refine ⟨2 * (800 / Real.pi * P + 2 * C + C ^ 2 + a), R + 2 * a, by linarith,
    fun k hl him hRk => ?_⟩
  have hkl : ‖I * k‖ = ‖k‖ := by simp
  have hr : 1 ≤ ‖k‖ := by linarith
  have hr0 : 0 < ‖k‖ := by linarith
  have hk : k ≠ 0 := norm_pos_iff.1 hr0
  have hrel := fredholmD_mul_neg hk
  have hsec := norm_le_of_sector ht' hl him
  obtain ⟨ρ, hρ, hBρ⟩ := hB (I * k) hl him (by rw [hkl]; linarith)
  have hdet := hD (I * k) hl.le (by rwa [hkl])
  obtain ⟨-, -, -, g4⟩ := hgap (I * k) hl him
  have hd := hdec ‖I * k‖ (I * k).re (by rwa [hkl]) hsec
  rw [hkl] at hρ hdet hd
  set Q := (Real.pi / (800 * k ^ 6) * cexp (-k ^ 2) : ℂ) with hQ
  have hE2 : cexp ((I * k) ^ 2 / 2) ^ 2 = cexp (-k ^ 2) := by
    rw [← Complex.exp_natCast_mul]; congr 1; push_cast; linear_combination k ^ 2 * I_sq
  have hQ0 : Q ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [hQ]; exact mul_ne_zero (by simp [hk, this]) (Complex.exp_ne_zero _)
  have hmain : fredholmD pot k * detM (I * k) = 1 + Q * (1 + ρ) ^ 2 := by
    rw [hrel, hBρ, hQ, ← hE2]
    have h1 : (I * k) ^ 2 = -k ^ 2 := by linear_combination k ^ 2 * I_sq
    have h2 : (-(rootHalfPi * cexp ((I * k) ^ 2 / 2) / (10 * (I * k) ^ 2)) * (1 + ρ) /
        (2 * (I * k))) ^ 2 = rootHalfPi ^ 2 * cexp ((I * k) ^ 2 / 2) ^ 2 * (1 + ρ) ^ 2 /
          (100 * ((I * k) ^ 2) ^ 2 * (4 * (I * k) ^ 2)) := by
      have : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
      field_simp; ring
    rw [h2, rootHalfPi_sq, h1]
    field_simp
    ring
  have hdet1 : ‖detM (I * k) - 1‖ ≤ 1 / 2 := hdet.trans (by
    rw [div_le_iff₀ hr0]; linarith)
  have hdet2 : 1 / 2 ≤ ‖detM (I * k)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - detM (I * k))
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith
  have hdet0 : detM (I * k) ≠ 0 := norm_pos_iff.1 (by linarith)
  have hQi : ‖1 / Q‖ ≤ 800 / Real.pi * P / ‖k‖ := by
    have hE : 1 / ‖cexp (-k ^ 2)‖ ≤ P / ‖k‖ ^ 7 := by
      rw [← hE2, norm_pow]
      refine le_trans ?_ hd
      have hpos := norm_pos_iff.2 (Complex.exp_ne_zero ((I * k) ^ 2 / 2))
      rw [div_le_iff₀ (by positivity)]
      linarith
    have : ‖1 / Q‖ = 800 / Real.pi * ‖k‖ ^ 6 * (1 / ‖cexp (-k ^ 2)‖) := by
      rw [hQ, norm_div, norm_mul, norm_div, norm_mul, norm_pow, norm_one, norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      have := norm_pos_iff.2 (Complex.exp_ne_zero (-k ^ 2))
      have := Real.pi_pos
      norm_num
      field_simp
    rw [this]
    calc _ ≤ 800 / Real.pi * ‖k‖ ^ 6 * (P / ‖k‖ ^ 7) := by gcongr
      _ = _ := by field_simp
  have hfin : fredholmD pot k / Q - 1 =
      (1 / Q + 2 * ρ + ρ ^ 2 - (detM (I * k) - 1)) / detM (I * k) := by
    rw [eq_div_iff hdet0, sub_mul, div_mul_eq_mul_div, hmain]
    field_simp
    ring
  have hρ2 : ‖ρ ^ 2‖ ≤ C ^ 2 / ‖k‖ := by
    rw [norm_pow]
    calc _ ≤ (C / ‖k‖) ^ 2 := by gcongr
      _ = C ^ 2 / ‖k‖ * (1 / ‖k‖) := by field_simp
      _ ≤ C ^ 2 / ‖k‖ * 1 := by gcongr; exact (div_le_one hr0).2 hr
      _ = _ := mul_one _
  have hρ1 : ‖2 * ρ‖ ≤ 2 * (C / ‖k‖) := by rw [norm_mul, norm_ofNat]; gcongr
  rw [hfin, norm_div]
  have hnum : ‖1 / Q + 2 * ρ + ρ ^ 2 - (detM (I * k) - 1)‖ ≤
      (800 / Real.pi * P + 2 * C + C ^ 2 + a) / ‖k‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hQi hρ1)) hρ2)) hdet)).trans (le_of_eq ?_)
    ring
  calc _ ≤ (800 / Real.pi * P + 2 * C + C ^ 2 + a) / ‖k‖ / (1 / 2) := by gcongr
    _ = _ := by ring

end Froese
