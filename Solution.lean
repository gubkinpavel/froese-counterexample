module

public import Froese.Defs
public import Froese.DetAnalytic

/-!
# Solution

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
Every theorem has the statement of `Challenge.lean` and is proved from the library `Froese`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Complex

namespace Froese


/-! ### Continuity points -/


/-! ### Theorem 1.1 -/




/-! ### Theorem 1.2 -/

/-- The Fredholm series converges absolutely for `k ≠ 0`, together with the integrals in its
terms, and `D` is analytic there. -/
theorem fredholmD_wellDefined :
    (∀ k : ℂ, k ≠ 0 → ∀ n : ℕ, Integrable fun x : Fin n → ℝ =>
      Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))) ∧
    (∀ k : ℂ, k ≠ 0 → Summable fun n : ℕ => ‖((n.factorial : ℂ))⁻¹ *
      ∫ x : Fin n → ℝ, Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))‖) ∧
    DifferentiableOn ℂ (fredholmD pot) {0}ᶜ := by
  exact fredholmD_wellDefined'




/-! ### Failure of the prediction -/



end Froese
