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
differ by `o(r²)`; this fails (`froese_prediction_fails`), so the conjecture is false
(`not_froeseConjecture`). The zeros of `D` are characterized by outgoing solutions of the
Schrödinger equation (`fredholmD_eq_zero_iff_outgoing`).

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
analytic function. It is zero at the points where `F` does not vanish and, by the convention of
Mathlib, where `F` is not analytic; `Φ_V` is entire and `D` is analytic for `k ≠ 0`. -/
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

/-- `μ` is the asymptotic angular distribution of the zeros of `F` at order `ρ`: the measures
`r^{-ρ} ∑_{0<|z|<r, F(z)=0} δ_{arg z}` on the circle, with multiplicities, converge weakly to `μ`
as `r → ∞`. -/
def HasAngularDistribution (F : ℂ → ℂ) (ρ : ℝ) (μ : Measure Circle) : Prop :=
  ∀ g : C(Circle, NNReal), Tendsto (fun r : ℝ =>
      (∑' z : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < r},
        (analyticOrderAt F z : ℝ≥0∞) * (g (Circle.exp (arg z)) : ℝ≥0∞)) / ENNReal.ofReal (r ^ ρ))
    atTop (𝓝 (∫⁻ ω, (g ω : ℝ≥0∞) ∂μ))

/-! ### Froese's conjecture and outgoing solutions -/

/-- `V` is superexponentially decreasing: for every `a > 0` there is `C` with
`|V(x)| ≤ C e^{-a|x|}`. -/
def SuperexpDecreasing (V : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ x : ℝ, |V x| ≤ C * Real.exp (-a * |x|)

/-- Froese's conjecture (Conjecture 1.2 of Froese, *Asymptotic distribution of resonances in one
dimension*, 1997) in the counting form (1.3): if `V` is real and superexponentially decreasing and
`V̂` has order `ρ > 0`, normal type and completely regular growth, then
`n(r,α,β) - n_Φ(r,α,β) = o(r^ρ)` for all sectors of the open lower half-plane bounded by
continuity points of the angular distribution of the zeros of `Φ_V`.

Froese asserts that the two angular distributions are identical, without restricting the sectors
to the lower half-plane. The restrictions made here (real `V`, normal type, the lower half-plane,
continuity points) only weaken the conjecture, and so strengthen its negation. The counts are
finite: `k D(k)` and `Φ_V` extend to entire functions that are not identically zero. -/
def FroeseConjecture : Prop :=
  ∀ (V : ℝ → ℝ) (ρ τ : ℝ), Measurable V → SuperexpDecreasing V → 0 < ρ → 0 < τ →
    HasOrder (fourierC V) ρ → HasType (fourierC V) ρ τ →
    CompletelyRegularGrowth (fourierC V) ρ →
    ∀ α β : ℝ, -Real.pi < α → α < β → β < 0 →
      IsContinuityAngle (Phi V) ρ α → IsContinuityAngle (Phi V) ρ β →
      Tendsto (fun r : ℝ => (((zeroCount (fredholmD V) (sector r α β)).toNat : ℝ) -
        ((zeroCount (Phi V) (sector r α β)).toNat : ℝ)) / r ^ ρ) atTop (𝓝 0)

/-- `f` is an outgoing solution of `-f'' + V f = k² f`: for some constants `c₊`, `c₋`,
`f(x) = e^{ikx} (c₊ + O(e^{-ax}))` as `x → +∞` and `f(x) = e^{-ikx} (c₋ + O(e^{ax}))` as
`x → -∞`, for every `a > 0`. For `Im k < 0` the function `e^{ikx}` grows at `+∞`, and the
superexponentially small error is what excludes an admixture of the decaying solution. Thus `f`
is a multiple of each of the two Jost solutions. -/
def IsOutgoing (V : ℝ → ℝ) (k : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ (∀ x : ℝ, -deriv (deriv f) x + (V x : ℂ) * f x = k ^ 2 * f x) ∧
    ∃ cp cm : ℂ, ∀ a : ℝ, 0 < a →
      ((fun x : ℝ => f x * cexp (-I * k * x) - cp) =O[atTop] fun x => Real.exp (-a * x)) ∧
      ((fun x : ℝ => f x * cexp (I * k * x) - cm) =O[atBot] fun x => Real.exp (a * x))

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

/-! ### Continuity points -/

/-- `IsContinuityAngle` has its usual meaning: if the zeros of `F` have an asymptotic angular
distribution `μ`, then `θ` is a continuity angle exactly when `μ` has no atom at `e^{iθ}`. -/
theorem isContinuityAngle_iff (F : ℂ → ℂ) (ρ : ℝ) (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : HasAngularDistribution F ρ μ) (θ : ℝ) :
    IsContinuityAngle F ρ θ ↔ μ {Circle.exp θ} = 0 := by
  sorry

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

/-- The zeros of `D` are the resonances of `H_V = -d²/dx² + V` in terms of the differential
equation: for `k ≠ 0`, `D(k) = 0` if and only if `-f'' + V f = k² f` has a nonzero outgoing
solution, that is, the two Jost solutions are linearly dependent. The identification with the
poles of the weighted resolvent `u (H_V - k²)⁻¹ v` is not formalized. -/
theorem fredholmD_eq_zero_iff_outgoing (k : ℂ) (hk : k ≠ 0) :
    fredholmD pot k = 0 ↔ ∃ f : ℝ → ℂ, f ≠ 0 ∧ IsOutgoing pot k f := by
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

/-- Froese's conjecture is false. The potential `V(x) = e^{-x²} cos(2x²)` is a counterexample. -/
theorem not_froeseConjecture : ¬ FroeseConjecture := by
  sorry

end Froese
