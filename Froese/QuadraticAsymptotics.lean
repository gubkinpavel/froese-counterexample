module

public import Froese.QuadraticTerm

/-!
# Asymptotics of the quadratic term (Lemma 3.2)

`S(λ) = 2U(k) = √(π/2) e^{λ²/2} / (5λ) · (1 + O(|λ|⁻²))` in the sector `|Im λ| ≤ Re λ / 3`, up to
the exponentially smaller contribution of the products `e^{-cx²} e^{-cy²}` and
`e^{-c̄x²} e^{-c̄y²}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

/-- `√(π/2)`. -/
def rootHalfPi : ℂ := (Real.pi / 2 : ℂ) ^ (1 / 2 : ℂ)

theorem rootHalfPi_sq : rootHalfPi ^ 2 = Real.pi / 2 := by
  rw [rootHalfPi, ← Complex.cpow_nat_mul]
  norm_num

/-- `∫_0^∞ e^{-b s² - a s} ds`. -/
def halfInt (b a : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), cexp (-b * s ^ 2 + -a * s)

theorem integrable_halfInt {b : ℂ} (hb : 0 < b.re) (a : ℂ) :
    IntegrableOn (fun s : ℝ => cexp (-b * s ^ 2 + -a * s)) (Ioi 0) := by
  have := integrable_cexp_quadratic (b := b) hb (-a) 0
  simpa using this.integrableOn

theorem norm_halfInt_le {b a : ℂ} (hb : b.re = 1 / 2) (ha : 0 ≤ a.re) :
    ‖halfInt b a‖ ≤ ∫ s : ℝ, Real.exp (-(1 / 2) * s ^ 2) := by
  have hi := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  refine (norm_integral_le_of_norm_le hi.integrableOn
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun s => (Real.exp_pos _).le))
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : (-b * (s : ℂ) ^ 2 + -a * s).re = -b.re * s ^ 2 - a.re * s := by
    rw [← ofReal_pow, add_re, re_mul_ofReal, re_mul_ofReal]; simp; ring
  rw [this, hb]
  have : 0 ≤ a.re * s := mul_nonneg ha (le_of_lt hs)
  linarith

theorem integral_sq_exp {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => s ^ 2 * Real.exp (-(r * s))) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-(r * s)) = 2 / r ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := r) (by norm_num) hr
  have h3 : (3 : ℝ) - 1 = (2 : ℕ) := by norm_num
  have h4 : Real.Gamma 3 = 2 := by
    simp
  have h5 : (1 / r) ^ (3 : ℝ) = 1 / r ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; simp
  simp only [h3, Real.rpow_natCast] at h
  rw [h4, h5] at h
  have h6 : ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-(r * s)) = 2 / r ^ 3 := by rw [h]; ring
  refine ⟨?_, h6⟩
  by_contra hn
  rw [integral_undef hn] at h6
  have : 0 < 2 / r ^ 3 := by positivity
  linarith

theorem norm_halfInt_sub_le {a : ℂ} (ha : 0 < a.re) :
    ‖halfInt (5 / 2) a - 1 / a‖ ≤ 5 / a.re ^ 3 := by
  have e1 : ∫ s in Ioi (0 : ℝ), cexp (-a * s) = 1 / a := by
    rw [integral_exp_mul_complex_Ioi (by simpa using ha)]
    simp [neg_div]
  have i1 := integrableOn_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
  obtain ⟨i2, e2⟩ := integral_sq_exp ha
  have e3 : 5 / a.re ^ 3 = ∫ s in Ioi (0 : ℝ), 5 / 2 * (s ^ 2 * Real.exp (-(a.re * s))) := by
    rw [integral_const_mul, e2]; ring
  rw [← e1, halfInt, ← integral_sub (integrable_halfInt (by norm_num) a) i1, e3]
  refine norm_integral_le_of_norm_le (i2.const_mul _)
    (Eventually.of_forall fun s => ?_)
  have h1 : cexp (-(5 / 2) * s ^ 2 + -a * s) - cexp (-a * s) =
      ((Real.exp (-(5 / 2 * s ^ 2)) - 1 : ℝ) : ℂ) * cexp (-a * s) := by
    rw [Complex.exp_add]; push_cast; ring_nf
  have h2 : ‖cexp (-a * s)‖ = Real.exp (-(a.re * s)) := by
    rw [Complex.norm_exp, re_mul_ofReal]; simp
  rw [h1, norm_mul, h2, norm_real, Real.norm_eq_abs, ← mul_assoc]
  gcongr
  have h3 := Real.add_one_le_exp (-(5 / 2 * s ^ 2))
  have h4 : Real.exp (-(5 / 2 * s ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg s])
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem integral_gaussJ (l : ℂ) {p q b a d : ℂ} (hb : p * q / (p + q) = b)
    (ha : 2 * q / (p + q) = a) (hd : p + q = d) (hb0 : 0 < b.re) :
    IntegrableOn (gaussJ l p q) (Ioi 0) ∧
    ∫ s in Ioi (0 : ℝ), gaussJ l p q s =
      (Real.pi / d) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / d) * halfInt b (a * l) := by
  subst hb ha hd
  exact ⟨(integrable_halfInt hb0 _).const_mul _, integral_const_mul _ _⟩

theorem norm_exp_sq_div (l : ℂ) :
    ‖cexp (l ^ 2 / (2 * cc))‖ = Real.exp ((l.re ^ 2 - l.im ^ 2 + 4 * (l.re * l.im)) / 10) ∧
    ‖cexp (l ^ 2 / (2 * cb))‖ = Real.exp ((l.re ^ 2 - l.im ^ 2 - 4 * (l.re * l.im)) / 10) := by
  have h : ∀ z w : ℂ, l ^ 2 / (2 * z) = l ^ 2 * z⁻¹ / 2 := fun z _ => by
    rw [div_eq_mul_inv, mul_inv]; ring
  have h2 : (cb)⁻¹ = (1 + 2 * I) / 5 := inv_conj_cc
  have e1 : l ^ 2 * ((1 - 2 * I) / 5) / 2 = ((1 / 10 : ℝ) : ℂ) * (l ^ 2 * (1 - 2 * I)) := by
    push_cast; ring
  have e2 : l ^ 2 * ((1 + 2 * I) / 5) / 2 = ((1 / 10 : ℝ) : ℂ) * (l ^ 2 * (1 + 2 * I)) := by
    push_cast; ring
  constructor
  · rw [Complex.norm_exp, h _ 0, inv_cc, e1, re_ofReal_mul]
    congr 1; simp [sq, mul_re, mul_im]; ring
  · rw [Complex.norm_exp, h _ 0, h2, e2, re_ofReal_mul]
    congr 1; simp [sq, mul_re, mul_im]; ring

/-- `S(λ)` as a combination of four half-line integrals. -/
theorem bornS_eq_halfInt {l : ℂ} (hl : 0 ≤ l.re) : bornS l =
    ((Real.pi / (2 * cc)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (2 * cc)) * halfInt (cc / 2) l +
      rootHalfPi * cexp (l ^ 2 / 2) * halfInt (5 / 2) (cb * l) +
      rootHalfPi * cexp (l ^ 2 / 2) * halfInt (5 / 2) (cc * l) +
      (Real.pi / (2 * cb)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (2 * cb)) * halfInt (cb / 2) l) / 2 := by
  have hc : cc ≠ 0 := cc_ne_zero
  have hb : cb ≠ 0 := by rw [cb]; simpa using hc
  have h2 : cc + cb = 2 := by rw [cb_eq, cc]; ring
  have h2' : cb + cc = 2 := by rw [add_comm, h2]
  have h5 : cc * cb = 5 := by rw [cb_eq, cc]; ring_nf; simp; norm_num
  have h5' : cb * cc = 5 := by rw [mul_comm, h5]
  obtain ⟨i1, e1⟩ := integral_gaussJ l (p := cc) (q := cc) (b := cc / 2) (a := 1) (d := 2 * cc)
    (by field_simp; norm_num) (by field_simp; norm_num) (by ring) (by simp [cc])
  obtain ⟨i2, e2⟩ := integral_gaussJ l (p := cc) (q := cb) (b := 5 / 2) (a := cb) (d := 2)
    (by rw [h2, h5]) (by rw [h2]; ring) h2 (by norm_num)
  obtain ⟨i3, e3⟩ := integral_gaussJ l (p := cb) (q := cc) (b := 5 / 2) (a := cc) (d := 2)
    (by rw [h2', h5']) (by rw [h2']; ring) h2' (by norm_num)
  obtain ⟨i4, e4⟩ := integral_gaussJ l (p := cb) (q := cb) (b := cb / 2) (a := 1) (d := 2 * cb)
    (by field_simp; norm_num) (by field_simp; norm_num) (by ring) (by simp [cb_eq])
  rw [one_mul] at e1 e4
  rw [bornS_eq hl, rootHalfPi, ← e1, ← e2, ← e3, ← e4, ← integral_add' i1 i2,
    ← integral_add' (i1.add i2) i3, ← integral_add' ((i1.add i2).add i3) i4, ← integral_div,
    ← integral_const_mul]
  congr 1; ext s
  rw [corrJ_eq]
  simp only [Pi.add_apply]
  ring

/-- Lemma 3.2 with explicit error terms. -/
theorem bornS_asymptotics : ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℂ, 0 < l.re → |l.im| ≤ l.re / 3 →
    ‖bornS l - rootHalfPi * cexp (l ^ 2 / 2) / (5 * l)‖ ≤
      K * (‖cexp (l ^ 2 / 2)‖ / l.re ^ 3 +
        Real.exp ((l.re ^ 2 - l.im ^ 2 + 4 * |l.re * l.im|) / 10)) := by
  set G := ∫ s : ℝ, Real.exp (-(1 / 2) * s ^ 2)
  have hG : 0 ≤ G := integral_nonneg fun s => (Real.exp_pos _).le
  set P1 := ‖(Real.pi / (2 * cc)) ^ (1 / 2 : ℂ)‖
  set P2 := ‖(Real.pi / (2 * cb)) ^ (1 / 2 : ℂ)‖
  have hP1 : 0 ≤ P1 := norm_nonneg _
  have hP2 : 0 ≤ P2 := norm_nonneg _
  refine ⟨135 * ‖rootHalfPi‖ + (P1 + P2) * G, by positivity, fun l hl him => ?_⟩
  have h0 : l ≠ 0 := fun h => by simp [h] at hl
  have him' := abs_le.1 him
  have hc : cc ≠ 0 := cc_ne_zero
  have hb : cb ≠ 0 := by rw [cb]; simpa using hc
  have r1 : (cb * l).re = l.re + 2 * l.im := by rw [cb_eq]; simp [mul_re]
  have r2 : (cc * l).re = l.re - 2 * l.im := by rw [cc]; simp [mul_re]
  have cube : ∀ x : ℝ, l.re / 3 ≤ x → 5 / x ^ 3 ≤ 135 / l.re ^ 3 := by
    intro x hx
    calc 5 / x ^ 3 ≤ 5 / (l.re / 3) ^ 3 := by gcongr
      _ = _ := by field_simp; norm_num
  have m1 := (norm_halfInt_sub_le (a := cb * l) (by rw [r1]; linarith)).trans
    (cube _ (by rw [r1]; linarith))
  have m2 := (norm_halfInt_sub_le (a := cc * l) (by rw [r2]; linarith)).trans
    (cube _ (by rw [r2]; linarith))
  have p1 := norm_halfInt_le (b := cc / 2) (a := l) (by simp [cc]) hl.le
  have p2 := norm_halfInt_le (b := cb / 2) (a := l) (by simp [cb_eq]) hl.le
  obtain ⟨n1, n2⟩ := norm_exp_sq_div l
  set X := Real.exp ((l.re ^ 2 - l.im ^ 2 + 4 * |l.re * l.im|) / 10)
  have x1 : ‖cexp (l ^ 2 / (2 * cc))‖ ≤ X := by
    rw [n1]; apply Real.exp_le_exp.2; linarith [le_abs_self (l.re * l.im)]
  have x2 : ‖cexp (l ^ 2 / (2 * cb))‖ ≤ X := by
    rw [n2]; apply Real.exp_le_exp.2; linarith [neg_abs_le (l.re * l.im)]
  have hsum : 1 / (cb * l) + 1 / (cc * l) = 2 / (5 * l) := by
    have h2 : cc + cb = 2 := by rw [cb_eq, cc]; ring
    have h5 : cc * cb = 5 := by rw [cb_eq, cc]; ring_nf; simp; norm_num
    rw [← h5, ← h2]; field_simp
  set E := cexp (l ^ 2 / 2)
  have key : bornS l - rootHalfPi * E / (5 * l) =
      ((Real.pi / (2 * cc)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (2 * cc)) * halfInt (cc / 2) l +
      rootHalfPi * E * (halfInt (5 / 2) (cb * l) - 1 / (cb * l)) +
      rootHalfPi * E * (halfInt (5 / 2) (cc * l) - 1 / (cc * l)) +
      (Real.pi / (2 * cb)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (2 * cb)) * halfInt (cb / 2) l) / 2 := by
    rw [bornS_eq_halfInt hl.le]
    linear_combination ((rootHalfPi * E) / 2) * hsum
  rw [key, norm_div, norm_ofNat]
  have hX : 0 < X := Real.exp_pos _
  have t1 : ‖(Real.pi / (2 * cc)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (2 * cc)) * halfInt (cc / 2) l‖ ≤
      P1 * X * G := by rw [norm_mul, norm_mul]; gcongr
  have t4 : ‖(Real.pi / (2 * cb)) ^ (1 / 2 : ℂ) * cexp (l ^ 2 / (2 * cb)) * halfInt (cb / 2) l‖ ≤
      P2 * X * G := by rw [norm_mul, norm_mul]; gcongr
  have t2 : ‖rootHalfPi * E * (halfInt (5 / 2) (cb * l) - 1 / (cb * l))‖ ≤
      ‖rootHalfPi‖ * ‖E‖ * (135 / l.re ^ 3) := by rw [norm_mul, norm_mul]; gcongr
  have t3 : ‖rootHalfPi * E * (halfInt (5 / 2) (cc * l) - 1 / (cc * l))‖ ≤
      ‖rootHalfPi‖ * ‖E‖ * (135 / l.re ^ 3) := by rw [norm_mul, norm_mul]; gcongr
  have tot := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  have a1 : 0 ≤ ‖rootHalfPi‖ * X := by positivity
  have a2 : 0 ≤ (P1 + P2) * G * (‖E‖ / l.re ^ 3) := by positivity
  have a3 : 0 ≤ (P1 + P2) * G * X := by positivity
  calc _ ≤ (P1 * X * G + ‖rootHalfPi‖ * ‖E‖ * (135 / l.re ^ 3) +
        ‖rootHalfPi‖ * ‖E‖ * (135 / l.re ^ 3) + P2 * X * G) / 2 := by gcongr
    _ = 135 * ‖rootHalfPi‖ * (‖E‖ / l.re ^ 3) + (P1 + P2) * G * X / 2 := by ring
    _ ≤ _ := by nlinarith

end Froese
