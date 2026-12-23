module

public import Mathlib

/-!
# A counterexample to Froese's conjecture: statements

Main results of `froese.tex` ("A counterexample to Froese's conjecture on the distribution of
resonances in one dimension", P. Gubkin).

For the potential `V(x) = exp(-x²) cos(2x²)` the function `Φ_V(k) = 1 + V̂(2k) V̂(-2k)` has
`4r²/(5π) + O(1)` zeros of modulus less than `r` in a sector about the negative imaginary axis
(`phi_zeroCount`), while the Fredholm determinant `D(k)` of `I + K(k)`, whose zeros in the open
lower half-plane are the resonances of `-d²/dx² + V`, has only finitely many zeros there
(`resonance_zeroCount_bounded`). Froese's conjecture predicts that the two counting functions
differ by `o(r²)` (`froese_prediction_fails`).

The determinant is defined by its Fredholm series. Zeros are counted with multiplicity,
in `ℕ∞`, so no finiteness is hidden in the counting function.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Filter Topology Complex

namespace Froese

/-! ### The determinant and the comparison function -/

/-- The Fourier transform `V̂(ζ) = ∫ e^{-iζx} V(x) dx` at a complex point `ζ`. -/
def fourierC (V : ℝ → ℝ) (ζ : ℂ) : ℂ := ∫ x : ℝ, cexp (-I * ζ * x) * (V x : ℂ)

/-- The kernel (1.1), `K(k;x,y) = (i/2k) u(x) e^{ik|x-y|} v(y)`, where `u = (sgn V)|V|^{1/2}` and
`v = |V|^{1/2}`. For `Im k > 0` it is the kernel of `u (-d²/dx² - k²)⁻¹ v`. -/
def kernelK (V : ℝ → ℝ) (k : ℂ) (x y : ℝ) : ℂ :=
  I / (2 * k) * ((Real.sign (V x) * √|V x| : ℝ) : ℂ) * cexp (I * k * (|x - y| : ℝ)) *
    ((√|V y| : ℝ) : ℂ)

/-- The Fredholm determinant `D(k) = det (I + K(k))`, given by the Fredholm series
`∑ₙ (1/n!) ∫_{ℝⁿ} det (K(k; xᵢ, xⱼ))ᵢⱼ dx`. -/
def fredholmD (V : ℝ → ℝ) (k : ℂ) : ℂ :=
  ∑' n : ℕ, ((n.factorial : ℂ))⁻¹ *
    ∫ x : Fin n → ℝ, Matrix.det (Matrix.of fun i j => kernelK V k (x i) (x j))

/-- The comparison function (1.2), `Φ_V(k) = 1 + V̂(2k) V̂(-2k)`. -/
def Phi (V : ℝ → ℝ) (k : ℂ) : ℂ := 1 + fourierC V (2 * k) * fourierC V (-2 * k)

/-! ### Zero counting and growth -/

/-- The open sector `{t e^{iθ} : 0 < t < r, α < θ < β}`. -/
def sector (r α β : ℝ) : Set ℂ :=
  {z | ∃ t θ : ℝ, 0 < t ∧ t < r ∧ α < θ ∧ θ < β ∧ z = t * cexp (θ * I)}

/-- The number of zeros of `F` in `S`, counted with multiplicity. The order is that of an
analytic function, and it is zero at the points where `F` does not vanish. -/
def zeroCount (F : ℂ → ℂ) (S : Set ℂ) : ℕ∞ := ∑' z : S, analyticOrderAt F z

/-- `M_F(r)`, the maximum of `|F|` on the circle `|z| = r`. -/
def maxModulus (F : ℂ → ℂ) (r : ℝ) : ℝ := sSup ((fun z => ‖F z‖) '' Metric.sphere 0 r)

/-- `F` has order `ρ`: `limsup log log M_F(r) / log r = ρ`. -/
def HasOrder (F : ℂ → ℂ) (ρ : ℝ) : Prop :=
  limsup (fun r : ℝ => ((Real.log (Real.log (maxModulus F r)) / Real.log r : ℝ) : EReal)) atTop
    = (ρ : EReal)

/-- `F` has type `τ` with respect to the order `ρ`: `limsup log M_F(r) / r^ρ = τ`. -/
def HasType (F : ℂ → ℂ) (ρ τ : ℝ) : Prop :=
  limsup (fun r : ℝ => ((Real.log (maxModulus F r) / r ^ ρ : ℝ) : EReal)) atTop = (τ : EReal)

/-- Completely regular growth of `F` with respect to the order `ρ`. There are a function `h` and
an exceptional set `E` of radii with `|E ∩ (0,R)| = o(R)` such that `h` is the indicator of `F`
(the upper limit of `r^{-ρ} log |F(r e^{iθ})|` over all radii, with `log 0 = -∞`), and
`r^{-ρ} log |F(r e^{iθ})| → h(θ)` uniformly in `θ` as `r → ∞`, `r ∉ E`. -/
def CompletelyRegularGrowth (F : ℂ → ℂ) (ρ : ℝ) : Prop :=
  ∃ (h : ℝ → ℝ) (E : Set ℝ), MeasurableSet E ∧
    Tendsto (fun R : ℝ => volume (E ∩ Set.Ioo 0 R) / ENNReal.ofReal R) atTop (𝓝 0) ∧
    (∀ θ : ℝ, limsup (fun r : ℝ =>
      ((r ^ (-ρ) : ℝ) : EReal) * ENNReal.log ‖F (r * cexp (θ * I))‖ₑ) atTop = (h θ : EReal)) ∧
    ∀ ε > 0, ∀ᶠ r : ℝ in atTop, r ∉ E → ∀ θ : ℝ, F (r * cexp (θ * I)) ≠ 0 ∧
      |r ^ (-ρ) * Real.log ‖F (r * cexp (θ * I))‖ - h θ| < ε

/-- `θ` is a continuity point of the asymptotic angular distribution of the zeros of `F` at
order `ρ`: the upper density of the zeros in the sector of half-opening `η` about `θ` tends to
zero with `η`. When the angular distribution exists as a weak limit of measures, this says that
the limit has no atom at `θ`. -/
def IsContinuityAngle (F : ℂ → ℂ) (ρ θ : ℝ) : Prop :=
  Tendsto (fun η : ℝ => limsup (fun r : ℝ =>
      (zeroCount F (sector r (θ - η) (θ + η)) : ℝ≥0∞) / ENNReal.ofReal (r ^ ρ)) atTop)
    (𝓝[>] 0) (𝓝 0)

/-! ### The example -/

/-- The potential (1.4), `V(x) = e^{-x²} cos(2x²)`. -/
def pot (x : ℝ) : ℝ := Real.exp (-x ^ 2) * Real.cos (2 * x ^ 2)

/-- `θ₋ = -π/2 - ε`. -/
def thetaMinus (ε : ℝ) : ℝ := -(Real.pi / 2) - ε

/-- `θ₊ = -π/2 + ε`. -/
def thetaPlus (ε : ℝ) : ℝ := -(Real.pi / 2) + ε

/-- The closed sector `S_ε = {k ≠ 0 : θ₋ ≤ arg k ≤ θ₊}`. -/
def closedSector (ε : ℝ) : Set ℂ :=
  {k | k ≠ 0 ∧ thetaMinus ε ≤ arg k ∧ arg k ≤ thetaPlus ε}

/-! ### Theorem 1.1 -/

/-- **Theorem 1.1**, first part: `V̂` has order two, normal type `1/(4√5)` and completely regular
growth. -/
theorem fourier_growth :
    HasOrder (fourierC pot) 2 ∧ HasType (fourierC pot) 2 (1 / (4 * √5)) ∧
      CompletelyRegularGrowth (fourierC pot) 2 := by
  sorry

/-- **Theorem 1.1**, second part: the angles `θ₋` and `θ₊` are continuity points of the angular
distribution of the zeros of `Φ_V`. -/
theorem phi_continuityAngles (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    IsContinuityAngle (Phi pot) 2 (thetaMinus ε) ∧
      IsContinuityAngle (Phi pot) 2 (thetaPlus ε) := by
  sorry

/-- **Theorem 1.1**, formula (1.5): `Φ_V` is entire and the number of its zeros in the sector is
`4r²/(5π) + O(1)`. -/
theorem phi_zeroCount (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    Differentiable ℂ (Phi pot) ∧ ∃ C : ℝ, ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε)) = n ∧
        |(n : ℝ) - 4 / (5 * Real.pi) * r ^ 2| ≤ C := by
  sorry

/-! ### Theorem 1.2 -/

/-- The Fredholm series converges absolutely for `k ≠ 0`, together with the integrals in its
terms, and `D` is analytic there. -/
theorem fredholmD_wellDefined :
    (∀ k : ℂ, k ≠ 0 → ∀ n : ℕ, Integrable fun x : Fin n → ℝ =>
      Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))) ∧
    (∀ k : ℂ, k ≠ 0 → Summable fun n : ℕ => ‖((n.factorial : ℂ))⁻¹ *
      ∫ x : Fin n → ℝ, Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))‖) ∧
    DifferentiableOn ℂ (fredholmD pot) {0}ᶜ := by
  sorry

/-- **Theorem 1.2**, formula (1.6): `D(k) = π/(800 k⁶) e^{-k²} (1 + O(1/|k|))` as `|k| → ∞`,
uniformly in `S_ε`. -/
theorem fredholmD_asymptotics (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ C R : ℝ, 0 < R ∧ ∀ k ∈ closedSector ε, R ≤ ‖k‖ →
      ‖fredholmD pot k / (Real.pi / (800 * k ^ 6) * cexp (-k ^ 2)) - 1‖ ≤ C / ‖k‖ := by
  sorry

/-- **Theorem 1.2**, conclusion: the sector contains finitely many zeros of `D`, that is,
`n(r, θ₋, θ₊) = O(1)`, with multiplicities. -/
theorem resonance_zeroCount_bounded (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    ∃ N : ℕ, ∀ r : ℝ,
      zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε)) ≤ N := by
  sorry

/-! ### Failure of the prediction -/

/-- The prediction (1.3) of Froese's conjecture, `n - n_Φ = o(r²)`, fails for `V`:
`(n_Φ(r,θ₋,θ₊) - n(r,θ₋,θ₊)) / r² → 4/(5π)`. Both counts are finite by `phi_zeroCount` and
`resonance_zeroCount_bounded`, so `ENat.toNat` loses nothing. -/
theorem froese_prediction_fails (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    Tendsto (fun r : ℝ =>
      (((zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ) -
        ((zeroCount (fredholmD pot) (sector r (thetaMinus ε) (thetaPlus ε))).toNat : ℝ)) / r ^ 2)
      atTop (𝓝 (4 / (5 * Real.pi))) := by
  sorry

end Froese
