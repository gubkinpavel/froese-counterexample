module

public import Mathlib

/-!
# Definitions used in the statements

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
It contains exactly the definitions of `Challenge.lean`.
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

end Froese
