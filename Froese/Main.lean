module

public import Froese.PhiCount

/-!
# Failure of the prediction (1.3)
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Froese

theorem froese_prediction_fails' (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    Tendsto (fun r : ℝ =>
      (((zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ) -
        ((zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ)) / r ^ 2)
      atTop (𝓝 (4 / (5 * Real.pi))) := by
  obtain ⟨-, C, hC⟩ := phi_zeroCount' ε hε hε'
  obtain ⟨N, hN⟩ := resonance_zeroCount_bounded' ε hε hε'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun r : ℝ => (C + N) / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with r hr
  obtain ⟨n, hn, hn'⟩ := hC r hr
  have h1 : ((zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ) ≤
      N := by
    exact_mod_cast ENat.toNat_le_of_le_natCast (hN r)
  set d := (zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat
  rw [hn, ENat.toNat_natCast]
  have h2 : ((n : ℝ) - d) / r ^ 2 - 4 / (5 * Real.pi) =
      (((n : ℝ) - 4 / (5 * Real.pi) * r ^ 2) - d) / r ^ 2 := by
    have := Real.pi_pos
    field_simp
    ring
  rw [h2, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ r ^ 2)]
  gcongr
  refine (norm_sub_le _ _).trans (add_le_add hn' ?_)
  rwa [Real.norm_of_nonneg (by positivity)]

end Froese
