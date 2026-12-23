module

public import Froese.Defs
public import Froese.DetAnalytic
public import Froese.Resonances
public import Froese.Outgoing
public import Froese.PhiCount
public import Froese.PhiContinuity
public import Froese.Main
public import Froese.ContinuityAngle
public import Froese.Growth
public import Froese.Conjecture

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

/-- `IsContinuityAngle` has its usual meaning: if the zeros of `F` have an asymptotic angular
distribution `μ`, then `θ` is a continuity angle exactly when `μ` has no atom at `e^{iθ}`. -/
theorem isContinuityAngle_iff (F : ℂ → ℂ) (ρ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : HasAngularDistribution F ρ μ) (θ : ℝ) :
    IsContinuityAngle F ρ θ ↔ μ {Circle.exp θ} = 0 := by
  exact isContinuityAngle_iff' F ρ μ hμ θ

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1**, first part: `V̂` has order two, normal type `1/(4√5)` and completely regular
growth. -/
theorem fourier_growth :
    HasOrder (fourierC pot) 2 ∧ HasType (fourierC pot) 2 (1 / (4 * √5)) ∧
      CompletelyRegularGrowth (fourierC pot) 2 := by
  exact fourier_growth'

/-- **Theorem 1.1**, second part: the angles `θ₋` and `θ₊` are continuity points of the angular
distribution of the zeros of `Φ_V`. -/
theorem phi_continuityAngles (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    IsContinuityAngle (Phi pot) 2 (thetaMinus ε) ∧
      IsContinuityAngle (Phi pot) 2 (thetaPlus ε) := by
  exact phi_continuityAngles' ε hε hε'

/-- **Theorem 1.1**, formula (1.5): `Φ_V` is entire and the number of its zeros in the sector is
`4r²/(5π) + O(1)`. -/
theorem phi_zeroCount (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    Differentiable ℂ (Phi pot) ∧ ∃ C : ℝ, ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε)) = n ∧
        |(n : ℝ) - 4 / (5 * Real.pi) * r ^ 2| ≤ C := by
  exact phi_zeroCount' ε hε hε'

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

/-- The zeros of `D` are the resonances of `H_V = -d²/dx² + V` in terms of the differential
equation: for `k ≠ 0`, `D(k) = 0` if and only if `-f'' + V f = k² f` has a nonzero outgoing
solution, that is, the two Jost solutions are linearly dependent. The identification with the
poles of the weighted resolvent `u (H_V - k²)⁻¹ v` is not formalized. -/
theorem fredholmD_eq_zero_iff_outgoing (k : ℂ) (hk : k ≠ 0) :
    fredholmD pot k = 0 ↔ ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsOutgoing pot k f := by
  exact fredholmD_eq_zero_iff_outgoing' k hk

/-- **Theorem 1.2**, formula (1.6): `D(k) = π/(800 k⁶) e^{-k²} (1 + O(1/|k|))` as `|k| → ∞`,
uniformly in `S_ε`. -/
theorem fredholmD_asymptotics (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ C R : ℝ, 0 < R ∧ ∀ k ∈ closedSector ε, R ≤ ‖k‖ →
      ‖fredholmD pot k / (Real.pi / (800 * k ^ 6) * cexp (-k ^ 2)) - 1‖ ≤ C / ‖k‖ := by
  exact fredholmD_asymptotics' ε hε hε'

/-- **Theorem 1.2**, conclusion: the sector contains finitely many zeros of `D`, that is,
`n(r, θ₋, θ₊) = O(1)`, with multiplicities. -/
theorem resonance_zeroCount_bounded (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ N : ℕ, ∀ r : ℝ,
      zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε)) ≤ N := by
  exact resonance_zeroCount_bounded' ε hε hε'

/-! ### Failure of the prediction -/

/-- The prediction (1.3) of Froese's conjecture, `n - n_Φ = o(r²)`, fails for `V`:
`(n_Φ(r,θ₋,θ₊) - n(r,θ₋,θ₊)) / r² → 4/(5π)`. Both counts are finite by `phi_zeroCount` and
`resonance_zeroCount_bounded`, so `ENat.toNat` loses nothing. -/
theorem froese_prediction_fails (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    Tendsto (fun r : ℝ =>
      (((zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ) -
        ((zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ)) / r ^ 2)
      atTop (𝓝 (4 / (5 * Real.pi))) := by
  exact froese_prediction_fails' ε hε hε'

/-- Froese's conjecture is false. The potential `V(x) = e^{-x²} cos(2x²)` is a counterexample. -/
theorem not_froeseConjecture : ¬ FroeseConjecture := by
  exact not_froeseConjecture_of fourier_growth phi_continuityAngles froese_prediction_fails

end Froese
