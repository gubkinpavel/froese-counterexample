module

public import Froese.Defs

/-!
# Counting zeros

Basic properties of `zeroCount`: the defining sum in `ℕ∞` always converges, so `zeroCount` has no
junk value; it is monotone in the set; it is finite on bounded sets for an entire function that is
not identically zero.
-/

@[expose] public section

open scoped ENNReal
open Filter Topology Complex Set

namespace Froese

theorem enatSummable {ι : Type*} (f : ι → ℕ∞) : Summable f :=
  ⟨⨆ s : Finset ι, ∑ i ∈ s, f i,
    tendsto_atTop_iSup fun _ _ h => Finset.sum_le_sum_of_subset h⟩

theorem enat_continuous_toENNReal : Continuous ((↑) : ℕ∞ → ℝ≥0∞) := by
  rw [continuous_iff_continuousAt]
  intro n
  induction n using ENat.recTopCoe with
  | top =>
    rw [ContinuousAt, ENat.toENNReal_top, ENNReal.tendsto_nhds_top_iff_nat]
    intro m
    have h : ∀ᶠ a : ℕ∞ in 𝓝 ⊤, (m : ℕ∞) < a := lt_mem_nhds (ENat.natCast_lt_top m)
    filter_upwards [h] with a ha
    exact_mod_cast ENat.toENNReal_lt.2 ha
  | coe n =>
    rw [ContinuousAt, ENat.nhds_natCast]
    exact tendsto_pure_nhds _ _

theorem enat_toENNReal_tsum {ι : Type*} (f : ι → ℕ∞) :
    ((∑' i, f i : ℕ∞) : ℝ≥0∞) = ∑' i, (f i : ℝ≥0∞) := by
  have h := (enatSummable f).hasSum.map ENat.toENNRealRingHom.toAddMonoidHom
    enat_continuous_toENNReal
  exact h.tsum_eq.symm

theorem zeroCount_toENNReal (F : ℂ → ℂ) (S : Set ℂ) :
    (zeroCount F S : ℝ≥0∞) = ∑' z : ℂ, S.indicator (fun z => (analyticOrderAt F z : ℝ≥0∞)) z := by
  rw [zeroCount, enat_toENNReal_tsum, ← tsum_subtype]

theorem zeroCount_mono (F : ℂ → ℂ) {S T : Set ℂ} (h : S ⊆ T) :
    zeroCount F S ≤ zeroCount F T := by
  rw [← ENat.toENNReal_le, zeroCount_toENNReal, zeroCount_toENNReal]
  exact tsum_le_tsum fun z => indicator_le_indicator_of_subset h (fun _ => zero_le) z

/-- Only the zeros matter. -/
theorem zeroCount_le_of_zeros {F : ℂ → ℂ} {S T : Set ℂ} (h : ∀ z ∈ S, F z = 0 → z ∈ T) :
    zeroCount F S ≤ zeroCount F T := by
  rw [← ENat.toENNReal_le, zeroCount_toENNReal, zeroCount_toENNReal]
  refine tsum_le_tsum fun z => ?_
  by_cases hS : z ∈ S
  · by_cases h0 : F z = 0
    · simp only [indicator_of_mem hS, indicator_of_mem (h z hS h0), le_refl]
    · rw [indicator_of_mem hS, analyticOrderAt_eq_zero.2 (Or.inr h0)]
      simp
  · rw [indicator_of_notMem hS]; exact zero_le

theorem zeroCount_congr {F G : ℂ → ℂ} {S : Set ℂ}
    (h : ∀ z ∈ S, analyticOrderAt F z = analyticOrderAt G z) :
    zeroCount F S = zeroCount G S :=
  tsum_congr fun z => h z z.2

/-- `zeroCount` as a finite sum over any finite set containing the zeros in `S`. -/
theorem zeroCount_eq_sum {F : ℂ → ℂ} {S : Set ℂ} (Z : Finset ℂ) (hZ : (Z : Set ℂ) ⊆ S)
    (h : ∀ z ∈ S, F z = 0 → z ∈ Z) : zeroCount F S = ∑ z ∈ Z, analyticOrderAt F z := by
  apply ENat.toENNReal_inj.1
  rw [zeroCount_toENNReal, tsum_eq_sum (s := Z)]
  · have : ((∑ z ∈ Z, analyticOrderAt F z : ℕ∞) : ℝ≥0∞) =
        ∑ z ∈ Z, (analyticOrderAt F z : ℝ≥0∞) := map_sum ENat.toENNRealRingHom _ _
    rw [this]
    exact Finset.sum_congr rfl fun z hz => indicator_of_mem (hZ hz) _
  · intro z hz
    by_cases hS : z ∈ S
    · rw [indicator_of_mem hS]
      have : F z ≠ 0 := fun h0 => hz (h z hS h0)
      simp [analyticOrderAt_eq_zero.2 (Or.inr this)]
    · exact indicator_of_notMem hS _

/-- An entire function that is not identically zero has finitely many zeros in a bounded set. -/
theorem finite_zeros {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) {S : Set ℂ}
    (hS : Bornology.IsBounded S) : {z ∈ S | F z = 0}.Finite := by
  obtain ⟨w, hw⟩ := h0
  have hA : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  have hK : IsCompact (closure S) := hS.isCompact_closure
  by_contra hinf
  obtain ⟨z, -, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
    (fun z hz => subset_closure hz.1)
  have hfr : ∃ᶠ y in 𝓝[≠] z, F y = 0 :=
    (accPt_iff_frequently_nhdsNE.1 hz).mono fun y hy => hy.2
  exact hw (hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z) hfr (mem_univ w))

theorem analyticOrderAt_ne_top_of_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h0 : ∃ z, F z ≠ 0) (z : ℂ) : analyticOrderAt F z ≠ ⊤ := by
  obtain ⟨w, hw⟩ := h0
  intro h
  have hA : AnalyticOnNhd ℂ F univ := fun z _ => hF.analyticAt z
  exact hw (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z)
    (analyticOrderAt_eq_top.1 h) (mem_univ w))

theorem zeroCount_ne_top {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : ∃ z, F z ≠ 0) {S : Set ℂ}
    (hS : Bornology.IsBounded S) : zeroCount F S ≠ ⊤ := by
  have hfin := finite_zeros hF h0 hS
  rw [zeroCount_eq_sum hfin.toFinset (fun z hz => (hfin.mem_toFinset.1 hz).1)
    fun z hz hz0 => hfin.mem_toFinset.2 ⟨hz, hz0⟩]
  exact ENat.sum_ne_top.2 fun z _ => analyticOrderAt_ne_top_of_entire hF h0 z

theorem sector_subset_ball (r α β : ℝ) : sector r α β ⊆ Metric.ball 0 r := by
  rintro z ⟨t, θ, h0, h1, -, -, rfl⟩
  simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0] using h1

theorem norm_pos_of_mem_sector {r α β : ℝ} {z : ℂ} (h : z ∈ sector r α β) : 0 < ‖z‖ := by
  obtain ⟨t, θ, h0, h1, -, -, rfl⟩ := h
  simpa [Complex.norm_exp_ofReal_mul_I] using h0.ne'

theorem sector_mono {r r' α α' β β' : ℝ} (hr : r ≤ r') (hα : α' ≤ α) (hβ : β ≤ β') :
    sector r α β ⊆ sector r' α' β' := by
  rintro z ⟨t, θ, h0, h1, h2, h3, rfl⟩
  exact ⟨t, θ, h0, h1.trans_le hr, hα.trans_lt h2, h3.trans_le hβ, rfl⟩

theorem isBounded_sector (r α β : ℝ) : Bornology.IsBounded (sector r α β) :=
  Metric.isBounded_ball.subset (sector_subset_ball r α β)

/-- A check of the definitions: `z - 1` has one zero in the sector `|z| < 2`, `|arg z| < 1`. -/
example : zeroCount (fun z => z - 1) (sector 2 (-1) 1) = 1 := by
  have h1 : (1 : ℂ) ∈ sector 2 (-1) 1 := ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp⟩
  rw [zeroCount_eq_sum {1} (by simpa using h1) fun z _ hz => by simpa [sub_eq_zero] using hz]
  simp

end Froese
