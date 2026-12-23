module

public import Froese.Defs

/-!
# The negation of Froese's conjecture

The potential `pot` is superexponentially decreasing, and `FroeseConjecture` contradicts the
results on `pot`. The latter enter as hypotheses, to be discharged in `Solution.lean`.
-/

@[expose] public section

open Filter Topology

namespace Froese

theorem superexpDecreasing_pot : SuperexpDecreasing pot := by
  intro a _
  refine ⟨Real.exp (a ^ 2 / 4), fun x => ?_⟩
  rw [pot, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
  apply Real.exp_le_exp.2
  nlinarith [sq_nonneg (|x| - a / 2), sq_abs x]

theorem measurable_pot : Measurable pot := by
  unfold pot
  fun_prop

/-- Froese's conjecture fails, given the results on `pot`. -/
theorem not_froeseConjecture_of
    (hgrowth : HasOrder (fourierC pot) 2 ∧ HasType (fourierC pot) 2 (1 / (4 * √5)) ∧
      CompletelyRegularGrowth (fourierC pot) 2)
    (hcont : ∀ ε : ℝ, 0 < ε → ε < Real.arctan (1 / 3) →
      IsContinuityAngle (Phi pot) 2 (thetaMinus ε) ∧ IsContinuityAngle (Phi pot) 2 (thetaPlus ε))
    (hlim : ∀ ε : ℝ, 0 < ε → ε < Real.arctan (1 / 3) → Tendsto (fun r : ℝ =>
      (((zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ) -
        ((zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ)) / r ^ 2)
      atTop (𝓝 (4 / (5 * Real.pi)))) :
    ¬ FroeseConjecture := by
  intro h
  have hpos : 0 < Real.arctan (1 / 3) := Real.arctan_pos.2 (by norm_num)
  have hlt : Real.arctan (1 / 3) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  set ε := Real.arctan (1 / 3) / 2 with hε
  have h0 : 0 < ε := by positivity
  have h1 : ε < Real.arctan (1 / 3) := by linarith
  have key := h pot 2 (1 / (4 * √5)) measurable_pot superexpDecreasing_pot two_pos (by positivity)
    hgrowth.1 hgrowth.2.1 hgrowth.2.2 (thetaMinus ε) (thetaPlus ε)
    (by unfold thetaMinus; linarith) (by unfold thetaMinus thetaPlus; linarith)
    (by unfold thetaPlus; linarith) (hcont ε h0 h1).1 (hcont ε h0 h1).2
  have hsum := key.add (hlim ε h0 h1)
  have hzero : (0 : ℝ) + 4 / (5 * Real.pi) = 0 := by
    refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr fun r => ?_)
    rw [Real.rpow_two]
    ring
  have : 0 < 4 / (5 * Real.pi) := by positivity
  linarith

end Froese
