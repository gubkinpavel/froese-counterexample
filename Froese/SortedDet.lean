module

public import Froese.Jost

/-!
# The determinants of the exponential kernel

`expDet λ x = det (e^{λ|xᵢ - xⱼ|})`. If the two smallest coordinates are `t ≤ y`, then the
determinant for `(t, y, x)` is `(1 - e^{2λ(y-t)})` times the determinant for `(y, x)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Set

namespace Froese

/-- `det (e^{λ|xᵢ - xⱼ|})`. -/
def expDet (l : ℂ) {n : ℕ} (x : Fin n → ℝ) : ℂ :=
  Matrix.det (Matrix.of fun i j => cexp (l * (|x i - x j| : ℝ)))

theorem expDet_perm (l : ℂ) {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    expDet l (x ∘ σ) = expDet l x :=
  Matrix.det_submatrix_equiv_self σ (Matrix.of fun i j => cexp (l * (|x i - x j| : ℝ)))

theorem expDet_cons_perm (l : ℂ) {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    expDet l (Fin.cons t (x ∘ σ) : Fin (n + 1) → ℝ) =
      expDet l (Fin.cons t x : Fin (n + 1) → ℝ) := by
  rw [← expDet_perm l (Fin.cons t x : Fin (n + 1) → ℝ) (Equiv.Perm.decomposeFin.symm (0, σ))]
  congr 1
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Equiv.Perm.decomposeFin_symm_apply_succ]

theorem continuous_expDet (l : ℂ) (n : ℕ) : Continuous fun x : Fin n → ℝ => expDet l x := by
  unfold expDet
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.of_apply]
  fun_prop

theorem expDet_bound (l : ℂ) {n : ℕ} (x : Fin n → ℝ) :
    ‖expDet l x‖ ≤ n.factorial * ∏ i, Real.exp (2 * ‖l‖ * |x i|) := by
  rw [expDet, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ‖Equiv.Perm.sign σ • ∏ i, Matrix.of (fun i j => cexp (l * (|x i - x j| : ℝ))) (σ i) i‖ ≤
        ∏ i, Real.exp (2 * ‖l‖ * |x i|) := by
    intro σ _
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, Matrix.of (fun i j => cexp (l * (|x i - x j| : ℝ))) (σ i) i‖
        = ∏ i, ‖cexp (l * (|x (σ i) - x i| : ℝ))‖ := by
      rw [← norm_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1]
    calc _ ≤ ∏ i, (Real.exp (‖l‖ * |x (σ i)|) * Real.exp (‖l‖ * |x i|)) := by
          refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          refine (norm_cexp_mul_le _ _).trans ?_
          rw [← Real.exp_add, ← mul_add, abs_abs]
          have := abs_sub (x (σ i)) (x i)
          gcongr
      _ = _ := by
          rw [Finset.prod_mul_distrib, Equiv.prod_comp σ fun i => Real.exp (‖l‖ * |x i|),
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← Real.exp_add]; ring_nf
  refine (Finset.sum_le_sum this).trans ?_
  simp [Fintype.card_perm]

theorem expDet_cons_cons (l : ℂ) {n : ℕ} {t y : ℝ} (x : Fin n → ℝ) (hty : t ≤ y)
    (hx : ∀ i, y ≤ x i) :
    expDet l (Fin.cons t (Fin.cons y x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ) =
      (1 - cexp (2 * l * (y - t : ℝ))) * expDet l (Fin.cons y x : Fin (n + 1) → ℝ) := by
  set z : Fin (n + 2) → ℝ := Fin.cons t (Fin.cons y x : Fin (n + 1) → ℝ) with hz
  set A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    Matrix.of fun i j => cexp (l * (|z i - z j| : ℝ)) with hA
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp
  have hdet := Matrix.det_updateRow_add_smul_self A h01 (-cexp (l * (y - t : ℝ)))
  have hz0 : z 0 = t := rfl
  have hz1 : z 1 = y := rfl
  have hrow0 : (A 0 + -cexp (l * (y - t : ℝ)) • A 1) 0 = 1 - cexp (2 * l * (y - t : ℝ)) := by
    simp only [Pi.add_apply, Pi.smul_apply, hA, Matrix.of_apply, hz0, hz1, smul_eq_mul]
    rw [sub_self, abs_zero, abs_of_nonneg (sub_nonneg.2 hty), neg_mul, ← Complex.exp_add]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    ring_nf
  have hrow : ∀ j : Fin (n + 1), (A 0 + -cexp (l * (y - t : ℝ)) • A 1) j.succ = 0 := by
    intro j
    have hj : y ≤ z j.succ := by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact le_rfl
      · exact hx i
    simp only [Pi.add_apply, Pi.smul_apply, hA, Matrix.of_apply, hz0, hz1, smul_eq_mul]
    rw [abs_sub_comm t, abs_sub_comm y, abs_of_nonneg (sub_nonneg.2 hj),
      abs_of_nonneg (sub_nonneg.2 (hty.trans hj)), neg_mul, ← Complex.exp_add, ← sub_eq_add_neg,
      sub_eq_zero]
    congr 1; push_cast; ring
  rw [show expDet l z = A.det from rfl, ← hdet, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ => ?_]
  · simp only [Matrix.updateRow_self, hrow0, Fin.val_zero, pow_zero, one_mul, add_zero]
    congr 1
  · simp only [Matrix.updateRow_self, hrow j, mul_zero, zero_mul]

/-- The determinant of the kernel (1.1) in terms of `expDet`. -/
theorem det_kernelK {k : ℂ} (hk : k ≠ 0) {n : ℕ} (x : Fin n → ℝ) :
    Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j)) =
      (-(1 / (2 * (I * k)))) ^ n * ((∏ i, (pot (x i) : ℂ)) * expDet (I * k) x) := by
  have h : (Matrix.of fun i j => kernelK pot k (x i) (x j)) =
      Matrix.of fun i j => ((√|pot (x j)| : ℝ) : ℂ) * (Matrix.of fun i j =>
        (-(1 / (2 * (I * k))) * ((Real.sign (pot (x i)) * √|pot (x i)| : ℝ) : ℂ)) *
        (Matrix.of fun i j => cexp (I * k * (|x i - x j| : ℝ))) i j) i j := by
    ext i j
    simp only [Matrix.of_apply, kernelK]
    have : I / (2 * k) = -(1 / (2 * (I * k))) := by
      field_simp
      simp
    rw [this]; ring
  rw [h, Matrix.det_mul_row, Matrix.det_mul_column, ← expDet, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∀ r : ℝ, ((√|r| : ℝ) : ℂ) * ((Real.sign r * √|r| : ℝ) : ℂ) = r := by
    intro r
    rw [← ofReal_mul]
    congr 1
    have h3 := Real.mul_self_sqrt (abs_nonneg r)
    rw [show √|r| * (r.sign * √|r|) = r.sign * (√|r| * √|r|) by ring, h3]
    rcases lt_trichotomy r 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  rw [← Finset.prod_congr rfl fun i _ => h2 (pot (x i)), Finset.prod_mul_distrib]
  ring

end Froese
