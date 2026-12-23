# A counterexample to Froese's conjecture: Lean formalization

Lean 4 / Mathlib formalization of the manuscript [froese.tex](froese.tex), "A counterexample to
Froese's conjecture on the distribution of resonances in one dimension" by Pavel Gubkin.

**Status:** all ten theorems of [Challenge.lean](Challenge.lean) are proved, with the axioms
`propext`, `Classical.choice` and `Quot.sound` only. The statements have not been audited by a
person yet.

## Result

Froese's conjecture (Conjecture 1.2 of R. Froese, *Asymptotic distribution of resonances in one
dimension*, J. Differential Equations 137 (1997)) says that for a superexponentially decreasing
potential `V`, whose Fourier transform `V̂` has completely regular growth, the resonances of
`-d²/dx² + V` have the same asymptotic angular distribution as the zeros of
`Φ_V(k) = 1 + V̂(2k) V̂(-2k)`. It is false for `V(x) = exp(-x²) cos(2x²)`. Below `0 < ε < arctan(1/3)`,
`θ± = -π/2 ± ε`, and `D(k) = det (I + K(k))` is the Fredholm determinant whose zeros in the open
lower half-plane are the resonances.

| Theorem | Content |
|---|---|
| `fourier_growth` | `V̂` has order 2, type `1/(4√5)` and completely regular growth |
| `phi_continuityAngles` | `θ±` are continuity points of the angular distribution of the zeros of `Φ_V` |
| `phi_zeroCount` | `Φ_V` is entire and has `4r²/(5π) + O(1)` zeros of modulus less than `r` between the angles `θ₋` and `θ₊` |
| `fredholmD_wellDefined` | the Fredholm series of `D(k)` converges absolutely for `k ≠ 0`, and `D` is analytic there |
| `fredholmD_asymptotics` | `D(k) = π/(800k⁶) e^{-k²} (1 + O(1/\|k\|))` uniformly in the closed sector |
| `resonance_zeroCount_bounded` | `D` has finitely many zeros in the sector |
| `froese_prediction_fails` | the difference of the two counts divided by `r²` tends to `4/(5π)`, not to 0 |
| `not_froeseConjecture` | the conjecture, in its counting form, is false |
| `fredholmD_eq_zero_iff_outgoing` | for `k ≠ 0`, `D(k) = 0` exactly when `-f'' + V f = k² f` has a nonzero outgoing solution |
| `isContinuityAngle_iff` | the definition of a continuity point agrees with the absence of an atom, when the angular distribution exists |

## Scope and conventions

- Mathlib has no Fredholm determinants, so `D` is defined by its Fredholm series. The
  identification of its zeros with the poles of the weighted resolvent `u (H_V - k²)⁻¹ v`, which is
  Froese's definition of resonances, is not formalized.
- `FroeseConjecture` is the counting form (1.3) for real potentials of normal type and sectors of
  the open lower half-plane bounded by continuity points. These restrictions weaken the conjecture
  and so strengthen its negation.
- Zeros are counted with multiplicity in `ℕ∞`.
- Levin's theorem on the existence of the angular distribution, the completely regular growth of
  `Φ_V` and the remarks of the manuscript are not formalized; no statement depends on them.

## Proof

The proof follows the manuscript, with these changes.

- **Determinant.** The kernel determinants are evaluated on ordered points, and the Fredholm series
  is identified with an integral of the Jost solution (`fredholmD_eq_jost`).
- **Scattering relation.** Formula (3.2), a rank-two perturbation of trace-class operators, is
  replaced by `D(k) D(-k) = 1 - β²` (`fredholmD_mul_neg`), where `β` is the off-diagonal entry. It
  is derived from the Volterra equations for the Jost solutions.
- **Asymptotics.** `β` is expanded to second order with an exact remainder. As in the manuscript,
  the quadratic term contains the product of the two complex Gaussians and dominates in the sector.
- **Zeros of `Φ_V`.** With `z = -k²/5` they are the solutions of `cos(2z + γ) = ± i A₀⁻¹ e^{-z}`.
  They are located with the inverse function theorem instead of Rouché's theorem.
- **Growth of `V̂`.** Lemma 2.1 is proved only for `V̂`, a sum of two exponentials, with an explicit
  exceptional set of radii.

## Layout

- `Challenge.lean`: definitions and statements, to be read by a mathematician.
- `Solution.lean`: the same statements with proofs from the library `Froese/`.
- `scripts/Statements.lean.in`: the single source from which both files are generated.
- `formalization.yaml`, `comparator.json`: metadata and Comparator configuration for the
  [Palomar registry](https://palomar-registry.org/). Submissions go to
  https://submit.palomar-registry.org/.
- `blueprint/`: the proof route and the list of gaps (in Russian).

## Checks

```text
lake exe cache get
scripts/check-project.sh
scripts/verify-comparator.sh
```

## Author, use of AI and licence

Pavel Gubkin. The Lean code, including the statements, was written by Claude Opus 5.6 in Claude
Code. The manuscript has its own AI disclosure. Details are in
[formalization.yaml](formalization.yaml).

The repository, including the manuscript `froese.tex` and `froese.pdf`, is licensed
under Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
