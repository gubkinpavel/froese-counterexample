# A counterexample to Froese's conjecture: Lean formalization

Lean 4 / Mathlib formalization of the manuscript [froese.tex](froese.tex), "A counterexample to
Froese's conjecture on the distribution of resonances in one dimension" by Pavel Gubkin.

**Status: in progress.** The statements are drafted in [Challenge.lean](Challenge.lean); none is
proved yet. The current state is recorded in [PLAN.md](PLAN.md) (in Russian).

## Result

For `V(x) = exp(-x²) cos(2x²)` there is a sector about the negative imaginary axis in which the
Schrödinger operator `-d²/dx² + V` has only finitely many resonances, while the function
`1 + V̂(2k) V̂(-2k)` has `4r²/(5π) + O(1)` zeros of modulus less than `r`. Froese's conjecture
predicts that the two counts differ by `o(r²)`. Resonances are the zeros of the Fredholm
determinant `det (I + K(k))`, which is defined here by its Fredholm series. They are also
characterized by outgoing solutions of the Schrödinger equation. The identification with the poles
of the weighted resolvent is not formalized.

The negation of the conjecture is stated for its counting form, for real potentials and sectors of
the lower half-plane bounded by continuity points of the angular distribution.

The planned proof follows the manuscript except for formula (3.2), which is derived from Jost
solutions instead of trace-class operators.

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
scripts/verify-comparator.sh   # needs at least one proved statement
```

## Author and licence

Pavel Gubkin. The repository, including the manuscript `froese.tex` and `froese.pdf`, is licensed
under Apache-2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
