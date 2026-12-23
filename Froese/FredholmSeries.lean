module

public import Froese.SortedDet
public import Froese.SymmetricIntegral

/-!
# The Fredholm series and the Jost solution

The term of order `n + 1` of the Fredholm series equals `-(1/(2λ)) ∫ V(y) (volt λ)^n 1 (y) dy`,
`λ = ik`. Hence the series converges absolutely and `D(k) = 1 - (1/(2λ)) ∫ V m`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

open Classical in
/-- `V` cut off to `(t, ∞)`. -/
def potCut (t x : ℝ) : ℂ := if t < x then (pot x : ℂ) else 0

theorem norm_potCut_le (t x : ℝ) : ‖potCut t x‖ ≤ |pot x| := by
  unfold potCut
  split_ifs
  · simp
  · simp

theorem measurable_potCut (t : ℝ) : Measurable (potCut t) := by
  have := measurable_pot
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Products `∏ h(xᵢ)` with `|h| ≤ |V|` are integrable against functions of product exponential
growth. -/
theorem integrable_prod_mul {n : ℕ} {h : ℝ → ℂ} (hm : Measurable h) (hh : ∀ x, ‖h x‖ ≤ |pot x|)
    {g : (Fin n → ℝ) → ℂ} (hg : Continuous g) {C a : ℝ}
    (hb : ∀ x, ‖g x‖ ≤ C * ∏ i, Real.exp (a * |x i|)) :
    Integrable fun x : Fin n → ℝ => (∏ i, h (x i)) * g x := by
  have h1 : Integrable fun x : Fin n → ℝ => ∏ i, |pot (x i)| * Real.exp (a * |x i|) :=
    Integrable.fintype_prod fun _ => integrable_pot_exp a
  have hm' : Measurable fun x : Fin n → ℝ => ∏ i, h (x i) :=
    Finset.measurable_fun_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  refine (h1.const_mul C).mono' (hm'.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_prod]
  calc _ ≤ (∏ i, |pot (x i)|) * (C * ∏ i, Real.exp (a * |x i|)) := by
        gcongr
        · exact hh _
        · exact hb x
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

/-- The integrand `∏ V(xᵢ) · det` on `(t, ∞)ⁿ`, for the points `t, x₁, …, xₙ`. -/
def cutTerm (l : ℂ) (n : ℕ) (t : ℝ) (x : Fin n → ℝ) : ℂ :=
  (∏ i, potCut t (x i)) * expDet l (Fin.cons t x : Fin (n + 1) → ℝ)

theorem integrable_cutTerm (l : ℂ) (n : ℕ) (t : ℝ) : Integrable (cutTerm l n t) := by
  refine integrable_prod_mul (measurable_potCut t) (norm_potCut_le t)
    ((continuous_expDet l (n + 1)).comp (by fun_prop))
    (C := (n + 1).factorial * Real.exp (2 * ‖l‖ * |t|)) (a := 2 * ‖l‖) fun x => ?_
  refine (expDet_bound l _).trans (le_of_eq ?_)
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

theorem integrable_fullTerm (l : ℂ) (n : ℕ) :
    Integrable fun x : Fin n → ℝ => (∏ i, (pot (x i) : ℂ)) * expDet l x :=
  integrable_prod_mul (h := fun x => (pot x : ℂ)) (by have := measurable_pot; fun_prop)
    (fun x => by simp) (continuous_expDet l n) (expDet_bound l)

theorem prod_ite_min {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (h : ∀ j, y < x j) :
    ∏ i, potCut y (x i) = ∏ i, (pot (x i) : ℂ) :=
  Finset.prod_congr rfl fun i _ => by simp [potCut, h i]

theorem prod_ite_min' {n : ℕ} (y : ℝ) (x : Fin n → ℝ) (h : ¬ ∀ j, y < x j) :
    ∏ i, potCut y (x i) = 0 := by
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [potCut, hj])

theorem integral_fullTerm_succ (l : ℂ) (n : ℕ) :
    ∫ x : Fin (n + 1) → ℝ, (∏ i, (pot (x i) : ℂ)) * expDet l x =
      (n + 1) * ∫ y : ℝ, (pot y : ℂ) * ∫ x, cutTerm l n y x := by
  rw [integral_eq_min_first (integrable_fullTerm l (n + 1))]
  · congr 2; ext y
    rw [← integral_const_mul]
    congr 1; ext x
    by_cases h : ∀ j, y < x j
    · rw [ite_eq_left h, cutTerm, prod_ite_min y x h, Fin.prod_univ_succ]
      simp [mul_assoc]
    · rw [ite_eq_right h, cutTerm, prod_ite_min' y x h]; simp
  · intro σ x
    rw [expDet_perm]
    congr 1
    exact Equiv.prod_comp σ fun i => (pot (x i) : ℂ)

theorem integral_cutTerm_succ (l : ℂ) (n : ℕ) (t : ℝ) :
    ∫ x, cutTerm l (n + 1) t x =
      (n + 1) * ∫ y in Ioi t, (1 - cexp (2 * l * (y - t : ℝ))) *
        ((pot y : ℂ) * ∫ x, cutTerm l n y x) := by
  rw [integral_eq_min_first (integrable_cutTerm l (n + 1) t),
    ← integral_indicator measurableSet_Ioi]
  · congr 2; ext y
    by_cases hy : t < y
    · rw [indicator_of_mem (show y ∈ Ioi t from hy), ← integral_const_mul, ← integral_const_mul]
      congr 1; ext x
      by_cases h : ∀ j, y < x j
      · rw [ite_eq_left h, cutTerm, cutTerm, prod_ite_min y x h, Fin.prod_univ_succ,
          expDet_cons_cons l x hy.le fun i => (h i).le]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [prod_ite_min t x fun i => hy.trans (h i), potCut, ite_eq_left hy]
        ring
      · rw [ite_eq_right h, cutTerm, prod_ite_min' y x h]; simp
    · rw [indicator_of_notMem (show y ∉ Ioi t from hy)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      have : cutTerm l (n + 1) t (Fin.cons y x) = 0 := by
        rw [cutTerm, Fin.prod_univ_succ]
        simp [potCut, hy]
      simp [this]
  · intro σ x
    rw [cutTerm, cutTerm, expDet_cons_perm]
    congr 1
    exact Equiv.prod_comp σ fun i => potCut t (x i)

theorem volume_fin_zero : (volume (univ : Set (Fin 0 → ℝ))).toReal = 1 := by
  simp [volume_pi]

/-- The iterates of the Volterra operator are the integrals of determinants. -/
theorem voltIt_eq (l : ℂ) (n : ℕ) (t : ℝ) :
    voltIt l n t = ((n.factorial : ℂ))⁻¹ * (-(1 / (2 * l))) ^ n * ∫ x, cutTerm l n t x := by
  induction n generalizing t with
  | zero =>
    have : ∀ x, cutTerm l 0 t x = 1 := fun x => by simp [cutTerm, expDet]
    simp [voltIt, this, measureReal_def, volume_fin_zero]
  | succ n ih =>
    rw [voltIt, volt, integral_cutTerm_succ, ← mul_assoc, ← integral_const_mul]
    congr 1; ext y
    rw [ih, kap, Nat.factorial_succ, div_eq_mul_one_div (_ - _)]
    generalize 1 / (2 * l) = q
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    push_cast
    field_simp
    ring

/-- The terms of the Fredholm series. -/
def fredTerm (k : ℂ) (n : ℕ) : ℂ := ((n.factorial : ℂ))⁻¹ *
  ∫ x : Fin n → ℝ, Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))

theorem fredTerm_zero (k : ℂ) : fredTerm k 0 = 1 := by
  simp [fredTerm, measureReal_def, volume_fin_zero]

theorem fredTerm_succ {k : ℂ} (hk : k ≠ 0) (n : ℕ) :
    fredTerm k (n + 1) = -(1 / (2 * (I * k))) * ∫ y, (pot y : ℂ) * voltIt (I * k) n y := by
  simp only [fredTerm, det_kernelK hk]
  rw [integral_const_mul, integral_fullTerm_succ]
  simp only [voltIt_eq, mul_left_comm _ (((n.factorial : ℂ))⁻¹ * _)]
  rw [integral_const_mul, Nat.factorial_succ]
  generalize 1 / (2 * (I * k)) = q
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp
  ring

theorem integrable_det {k : ℂ} (hk : k ≠ 0) (n : ℕ) : Integrable fun x : Fin n → ℝ =>
    Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j)) := by
  simp only [det_kernelK hk]
  exact (integrable_fullTerm _ n).const_mul _

/-- `∫ |V(y)| e^{b|y|} dy`. -/
def potI (b : ℝ) : ℝ := ∫ y, |pot y| * Real.exp (b * |y|)

theorem potI_nonneg (b : ℝ) : 0 ≤ potI b := integral_nonneg fun y => by positivity

/-- The bound for the terms of the series; the constant depends only on a bound for `|k|`. -/
theorem norm_mul_fredTerm_succ_le {k : ℂ} (hk : k ≠ 0) {b : ℝ} (hb : 2 * ‖k‖ + 1 ≤ b) (n : ℕ) :
    ‖2 * (I * k) * fredTerm k (n + 1)‖ ≤ jostK b * (1 / 2) ^ n * potI b := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  have hb' : 2 * ‖I * k‖ + 1 ≤ b := by simpa using hb
  have : 2 * (I * k) * fredTerm k (n + 1) = -∫ y, (pot y : ℂ) * voltIt (I * k) n y := by
    rw [fredTerm_succ hk]; field_simp
  rw [this, norm_neg, potI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_pot_exp b).const_mul _)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ |pot y| * (jostK b * (1 / 2) ^ n * Real.exp (b * |y|)) := by
        gcongr; exact voltIt_bound hb' n y
    _ = _ := by ring

theorem summable_fredTerm {k : ℂ} (hk : k ≠ 0) : Summable fun n => ‖fredTerm k n‖ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_half (jostK (2 * ‖k‖ + 1)) (potI (2 * ‖k‖ + 1))).mul_left (‖2 * (I * k)‖⁻¹))
  have h := norm_mul_fredTerm_succ_le hk le_rfl n
  have h0 : 0 < ‖2 * (I * k)‖ := by simpa using hk
  rw [norm_mul] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' h0]

/-- `D(k) = 1 - (1/(2λ)) ∫ V m`, `λ = ik`. -/
theorem fredholmD_eq_jost {k : ℂ} (hk : k ≠ 0) :
    fredholmD pot k = 1 - 1 / (2 * (I * k)) * ∫ y, (pot y : ℂ) * jost (I * k) y := by
  have hl : I * k ≠ 0 := mul_ne_zero I_ne_zero hk
  change ∑' n, fredTerm k n = _
  rw [(summable_fredTerm hk).of_norm.tsum_eq_zero_add, fredTerm_zero]
  simp only [fredTerm_succ hk]
  have := hasSum_integral_voltIt hl (g := fun _ => 1) continuous_const (A := 1) (a := 0)
    (by simp) univ
  simp only [one_mul, Measure.restrict_univ] at this
  rw [tsum_mul_left, this.tsum_eq]
  ring

end Froese
