module

public import Mathlib

/-!
# Integrals of symmetric functions

For an integrable symmetric function `f` on `ℝⁿ⁺¹`,
`∫ f = (n+1) ∫ dy ∫_{x₁,…,xₙ > y} f(y, x₁, …, xₙ) dx`:
split the space according to which coordinate is the smallest.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Froese

theorem volume_tie {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let p : Submodule ℝ (Fin n → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i - LinearMap.proj j)
  have hp : p ≠ ⊤ := by
    intro ht
    have : Pi.single i (1 : ℝ) ∈ p := ht ▸ Submodule.mem_top
    simp [p, h.symm] at this
  have := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) p hp
  convert this using 2
  ext x
  simp [p, sub_eq_zero]

theorem ae_injective (n : ℕ) : ∀ᵐ x : Fin n → ℝ, Function.Injective x := by
  have : ∀ᵐ x : Fin n → ℝ, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases h : i = j
    · simp [h]
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_tie h)] with x hx _ using hx
  filter_upwards [this] with x hx i j hij
  by_contra h
  exact hx i j h hij

open Classical in
theorem sum_isMin {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) (c : ℂ) :
    ∑ i, (if ∀ j : Fin n, x i < x (i.succAbove j) then c else 0) = c := by
  obtain ⟨i, hi⟩ := Finite.exists_min x
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left]
    intro j
    exact lt_of_le_of_ne (hi _) fun h => (Fin.succAbove_ne i j).symm (hx h)
  · intro j _ hj
    rw [ite_eq_right]
    intro h
    obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj.symm
    exact absurd (h m) (by rw [hm]; exact not_lt.2 (hi j))
  · simp

open Classical in
theorem integral_eq_min_first {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hf : Integrable f)
    (hs : ∀ (σ : Equiv.Perm (Fin (n + 1))) x, f (x ∘ σ) = f x) :
    ∫ x, f x = (n + 1) * ∫ y : ℝ, ∫ x : Fin n → ℝ,
      if ∀ j, y < x j then f (Fin.cons y x) else 0 := by
  have hmeas : ∀ i : Fin (n + 1),
      MeasurableSet {x : Fin (n + 1) → ℝ | ∀ j : Fin n, x i < x (i.succAbove j)} := by
    intro i
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply _)
      (measurable_pi_apply _)
  have hint : ∀ i : Fin (n + 1), Integrable fun x : Fin (n + 1) → ℝ =>
      if ∀ j : Fin n, x i < x (i.succAbove j) then f x else 0 := fun i =>
    (hf.indicator (hmeas i)).congr (Filter.Eventually.of_forall fun x => by
      simp only [indicator_apply, mem_ofPred_eq])
  have h1 : ∫ x, f x = ∑ i : Fin (n + 1), ∫ x : Fin (n + 1) → ℝ,
      if ∀ j : Fin n, x i < x (i.succAbove j) then f x else 0 := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae ?_
    filter_upwards [ae_injective (n + 1)] with x hx
    exact (sum_isMin hx (f x)).symm
  have h2 : ∀ i : Fin (n + 1), (∫ x : Fin (n + 1) → ℝ,
      if ∀ j : Fin n, x i < x (i.succAbove j) then f x else 0) =
      ∫ y : ℝ, ∫ x : Fin n → ℝ, if ∀ j, y < x j then f (Fin.cons y x) else 0 := by
    intro i
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
    have hi := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (hint i)
    rw [← hmp.integral_comp' (g := fun x : Fin (n + 1) → ℝ =>
      if ∀ j : Fin n, x i < x (i.succAbove j) then f x else 0)]
    have he : ∀ p : ℝ × (Fin n → ℝ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm p =
          i.insertNth p.1 p.2 := fun p => rfl
    have hc : ∀ p : ℝ × (Fin n → ℝ), f (i.insertNth p.1 p.2) = f (Fin.cons p.1 p.2) := by
      intro p
      rw [← Fin.insertNth_comp_cycleRange_symm i p.1 p.2]
      exact (hs _ _).symm
    simp only [Function.comp_def, he, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      hc] at hi ⊢
    exact integral_prod _ hi
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i]
  simp

end Froese
