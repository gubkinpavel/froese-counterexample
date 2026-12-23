module

public import Froese.CosRoots
public import Froese.Resonances

/-!
# Counting the zeros of `Φ_V` (formula (1.5))
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ENNReal

namespace Froese

theorem zeroCount_split (F : ℂ → ℂ) (S T : Set ℂ) :
    zeroCount F S = zeroCount F (S ∩ T) + zeroCount F (S \ T) := by
  apply ENat.toENNReal_inj.1
  rw [ENat.toENNReal_add, zeroCount_toENNReal, zeroCount_toENNReal, zeroCount_toENNReal,
    ← tsum_add]
  refine tsum_congr fun z => ?_
  by_cases hS : z ∈ S <;> by_cases hT : z ∈ T <;> simp [hS, hT]

/-- A set in which all zeros are simple. -/
theorem zeroCount_eq_ncard {F : ℂ → ℂ} {S : Set ℂ} (hfin : {z ∈ S | F z = 0}.Finite)
    (h : ∀ z ∈ S, F z = 0 → analyticOrderAt F z = 1) :
    zeroCount F S = ({z ∈ S | F z = 0}.ncard : ℕ∞) := by
  rw [zeroCount_eq_sum hfin.toFinset (fun z hz => (hfin.mem_toFinset.1 hz).1)
    fun z hz hz0 => hfin.mem_toFinset.2 ⟨hz, hz0⟩, ncard_eq_toFinset_card _ hfin,
    Finset.sum_congr rfl fun z hz => h z (hfin.mem_toFinset.1 hz).1 (hfin.mem_toFinset.1 hz).2]
  simp

theorem Phi_pot_zero_ne : Phi pot 0 ≠ 0 := by
  rw [Phi_pot, cosG]
  have : (1 + ampA ^ 2 * cexp (2 * (-0 ^ 2 / 5)) * Complex.cos (2 * (-0 ^ 2 / 5) + gam) ^ 2 : ℂ) =
      ((1 + (ampA * Real.cos gam) ^ 2 : ℝ) : ℂ) := by
    push_cast; simp; ring
  rw [this]
  exact_mod_cast (by positivity : 1 + (ampA * Real.cos gam) ^ 2 ≠ 0)

theorem analyticOrderAt_Phi {k : ℂ} (hk : k ≠ 0) :
    analyticOrderAt (Phi pot) k = analyticOrderAt cosG (-k ^ 2 / 5) := by
  have hd : HasDerivAt (fun k : ℂ => -k ^ 2 / 5) (-(2 * k) / 5) k := by
    have := ((hasDerivAt_pow 2 k).neg).div_const 5
    simpa using this
  rw [show Phi pot = cosG ∘ fun k => -k ^ 2 / 5 from funext Phi_pot]
  refine analyticOrderAt_comp_of_deriv_ne_zero ?_ ?_
  · exact (by fun_prop : Differentiable ℂ fun k : ℂ => -k ^ 2 / 5).analyticAt _
  · rw [hd.deriv]; simpa using hk

/-- `z = -k²/5` in polar coordinates. -/
theorem zvar_polar (t θ : ℝ) :
    -((t : ℂ) * cexp (θ * I)) ^ 2 / 5 =
      ((t ^ 2 / 5 : ℝ) : ℂ) * cexp ((2 * θ + Real.pi : ℝ) * I) := by
  have : cexp ((2 * θ + Real.pi : ℝ) * I) = -cexp (θ * I) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring_nf
  rw [this]; push_cast; ring

theorem zvar_re (t θ : ℝ) :
    (-((t : ℂ) * cexp (θ * I)) ^ 2 / 5).re = t ^ 2 / 5 * Real.cos (2 * θ + Real.pi) := by
  rw [zvar_polar, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem zvar_im (t θ : ℝ) :
    (-((t : ℂ) * cexp (θ * I)) ^ 2 / 5).im = t ^ 2 / 5 * Real.sin (2 * θ + Real.pi) := by
  rw [zvar_polar, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem zvar_norm (k : ℂ) : ‖-k ^ 2 / 5‖ = ‖k‖ ^ 2 / 5 := by
  rw [norm_div, norm_neg, norm_pow, norm_ofNat]

theorem zvar_injOn {k k' : ℂ} (h : k.im < 0) (h' : k'.im < 0) (he : -k ^ 2 / 5 = -k' ^ 2 / 5) :
    k = k' := by
  have h1 : k ^ 2 = k' ^ 2 := by linear_combination (-5) * he
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact h2
  · rw [h2, neg_im] at h; linarith

theorem im_neg_of_mem_sector {r α β : ℝ} (hα : -Real.pi ≤ α) (hβ : β ≤ 0) {k : ℂ}
    (hk : k ∈ sector r α β) : k.im < 0 := by
  obtain ⟨t, θ, ht, -, h1, h2, rfl⟩ := hk
  rw [im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ) (by linarith) (by linarith)
  nlinarith

theorem arctan_third_lt : Real.arctan (1 / 3) < Real.pi / 4 := by
  rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)

/-- The point `k` of the lower half-plane with `-k²/5 = z`. -/
def kOf (z : ℂ) : ℂ := (√(5 * ‖z‖) : ℝ) * cexp ((-(Real.pi / 2) + arg z / 2 : ℝ) * I)

theorem zvar_kOf (z : ℂ) : -(kOf z) ^ 2 / 5 = z := by
  rw [kOf, zvar_polar, Real.sq_sqrt (by positivity)]
  have : ((2 * (-(Real.pi / 2) + arg z / 2) + Real.pi : ℝ) : ℂ) = arg z := by
    push_cast; ring
  rw [this, mul_div_cancel_left₀ _ (by norm_num), Complex.norm_mul_exp_arg_mul_I]

theorem kOf_mem_sector {z : ℂ} {r ε : ℝ} (hz : z ≠ 0) (hr : 0 < r) (h1 : 5 * ‖z‖ < r ^ 2)
    (h2 : |arg z| < 2 * ε) : kOf z ∈ sector r (thetaMinus ε) (thetaPlus ε) := by
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  have := norm_pos_iff.2 hz
  exact ⟨√(5 * ‖z‖), _, by positivity, (Real.sqrt_lt' hr).2 h1, by unfold thetaMinus; linarith,
    by unfold thetaPlus; linarith, rfl⟩

theorem abs_arg_lt {z : ℂ} {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < Real.pi / 2) (hre : 0 < z.re)
    (him : |z.im| < Real.tan φ * z.re) : |arg z| < φ := by
  have h0 : |arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  obtain ⟨h1, h2⟩ := abs_lt.1 h0
  obtain ⟨h3, h4⟩ := abs_lt.1 him
  have ht : Real.tan (arg z) * z.re = z.im := by
    rw [Complex.tan_arg]; field_simp
  refine abs_lt.2 ⟨?_, ?_⟩
  · refine (Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨h1, h2⟩).1 ?_
    rw [Real.tan_neg]
    nlinarith
  · refine (Real.strictMonoOn_tan.lt_iff_lt ⟨h1, h2⟩ ⟨by linarith, by linarith⟩).1 ?_
    nlinarith

end Froese
