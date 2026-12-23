module

public import Froese.FredholmSeries
public import Froese.HolomorphicIntegral
public import Froese.ZeroCount

/-!
# Analyticity of the Fredholm determinant

`D` is analytic in `k ≠ 0`, and `k D(k)` extends to an entire function. Hence `D` has finitely many
zeros in every bounded set, with multiplicities.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set

namespace Froese

theorem differentiableOn_fredTerm (n : ℕ) : DifferentiableOn ℂ (fun k => fredTerm k n) {0}ᶜ := by
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_integral isOpen_compl_singleton
    (fun k hk => (integrable_det hk n).aestronglyMeasurable) (fun x => ?_) fun k₀ hk₀ => ?_
  · have : DifferentiableOn ℂ (fun k => (-(1 / (2 * (I * k)))) ^ n *
        ((∏ i, (pot (x i) : ℂ)) * expDet (I * k) x)) {0}ᶜ := by
      have h1 : Differentiable ℂ fun k => expDet (I * k) x := by
        simp only [expDet, Matrix.det_apply, Matrix.of_apply]
        fun_prop
      have h2 : DifferentiableOn ℂ (fun k : ℂ => 1 / (2 * (I * k))) {0}ᶜ := by
        refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun k hk => ?_
        simpa using hk
      exact (h2.neg.pow n).mul ((h1.const_mul _).differentiableOn)
    exact this.congr fun k hk => det_kernelK hk x
  · have hk : 0 < ‖k₀‖ := norm_pos_iff.2 hk₀
    set B : ℝ := (1 / ‖k₀‖) ^ n * n.factorial with hB
    refine ⟨‖k₀‖ / 2, by positivity, fun x : Fin n → ℝ =>
      B * ∏ i, (|pot (x i)| * Real.exp (2 * (2 * ‖k₀‖) * |x i|)),
      (Integrable.fintype_prod fun _ => integrable_pot_exp _).const_mul _, fun k hkb x => ?_⟩
    have hd : ‖k - k₀‖ < ‖k₀‖ / 2 := by simpa [dist_eq_norm] using hkb
    have h1 : ‖k₀‖ / 2 ≤ ‖k‖ := by
      have := norm_sub_norm_le k₀ k; rw [norm_sub_rev] at this; linarith
    have h2 : ‖k‖ ≤ 2 * ‖k₀‖ := by have := norm_sub_norm_le k k₀; linarith
    have hk0 : k ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [det_kernelK hk0, norm_mul, norm_mul, norm_pow, norm_prod]
    have h3 : ‖-(1 / (2 * (I * k)))‖ ≤ 1 / ‖k₀‖ := by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul, norm_I, one_mul, norm_ofNat]
      exact one_div_le_one_div_of_le hk (by linarith)
    have h4 : ‖expDet (I * k) x‖ ≤
        n.factorial * ∏ i, Real.exp (2 * (2 * ‖k₀‖) * |x i|) := by
      refine (expDet_bound _ x).trans ?_
      rw [norm_mul, norm_I, one_mul]
      gcongr
    calc _ ≤ (1 / ‖k₀‖) ^ n * ((∏ i, ‖(pot (x i) : ℂ)‖) *
          (n.factorial * ∏ i, Real.exp (2 * (2 * ‖k₀‖) * |x i|))) := by gcongr
      _ = _ := by
        simp only [norm_real, Real.norm_eq_abs, Finset.prod_mul_distrib, hB]; ring

theorem differentiableOn_fredholmD : DifferentiableOn ℂ (fredholmD pot) {0}ᶜ := by
  intro k₀ hk₀
  have hk : 0 < ‖k₀‖ := norm_pos_iff.2 hk₀
  set b := 2 * (2 * ‖k₀‖) + 1
  have hsub : ∀ k ∈ Metric.ball k₀ (‖k₀‖ / 2), ‖k₀‖ / 2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2 * ‖k₀‖ := by
    intro k hkb
    have hd : ‖k - k₀‖ < ‖k₀‖ / 2 := by simpa [dist_eq_norm] using hkb
    have h1 := norm_sub_norm_le k₀ k
    have h2 := norm_sub_norm_le k k₀
    rw [norm_sub_rev] at h1
    constructor <;> linarith
  have hne : ∀ k ∈ Metric.ball k₀ (‖k₀‖ / 2), k ≠ 0 := fun k hk' =>
    norm_pos_iff.1 (lt_of_lt_of_le (by linarith) (hsub k hk').1)
  have key : DifferentiableOn ℂ (fun k => ∑' n, fredTerm k (n + 1))
      (Metric.ball k₀ (‖k₀‖ / 2)) := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_half (jostK b) (potI b)).mul_left (‖k₀‖⁻¹))
      (fun n => (differentiableOn_fredTerm (n + 1)).mono hne) Metric.isOpen_ball fun n k hk' => ?_
    obtain ⟨h1, h2⟩ := hsub k hk'
    have h := norm_mul_fredTerm_succ_le (hne k hk') (b := b) (by simp only [b]; linarith) n
    rw [norm_mul] at h
    have h3 : ‖2 * (I * k)‖ = 2 * ‖k‖ := by simp
    rw [← div_eq_inv_mul, le_div_iff₀' hk]
    refine le_trans ?_ h
    rw [h3]
    gcongr
    linarith
  have h2 : DifferentiableOn ℂ (fredholmD pot) (Metric.ball k₀ (‖k₀‖ / 2)) := by
    refine ((differentiableOn_const (1 : ℂ)).add key).congr fun k hk' => ?_
    change ∑' n, fredTerm k n = _
    rw [(summable_fredTerm (hne k hk')).of_norm.tsum_eq_zero_add, fredTerm_zero]
    rfl
  exact ((h2 k₀ (Metric.mem_ball_self (by positivity))).differentiableAt
    (Metric.ball_mem_nhds _ (by positivity))).differentiableWithinAt

/-- Boundedness of `k D(k)` near `k = 0`. -/
theorem norm_mul_fredholmD_le {k : ℂ} (hk : k ≠ 0) (h1 : ‖k‖ ≤ 1) :
    ‖k * fredholmD pot k‖ ≤ 1 + 2 * jostK 3 * potI 3 := by
  have h : k * fredholmD pot k = k + -I / 2 * ∑' n, 2 * (I * k) * fredTerm k (n + 1) := by
    change k * ∑' n, fredTerm k n = _
    rw [(summable_fredTerm hk).of_norm.tsum_eq_zero_add, fredTerm_zero, tsum_mul_left]
    linear_combination (k * ∑' n, fredTerm k (n + 1)) * I_sq
  have h2 : ‖∑' n, 2 * (I * k) * fredTerm k (n + 1)‖ ≤ 2 * jostK 3 * potI 3 := by
    rw [← tsum_half]
    exact tsum_of_norm_bounded (summable_half _ _).hasSum
      fun n => norm_mul_fredTerm_succ_le hk (by linarith) n
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul]
  have : ‖-I / 2‖ = 1 / 2 := by simp
  rw [this]
  linarith [norm_nonneg (∑' n, 2 * (I * k) * fredTerm k (n + 1))]

/-- `k D(k)`, extended to `k = 0` by continuity. Up to a factor this is the Wronskian of the
Jost solutions. -/
def detEntire : ℂ → ℂ :=
  Function.update (fun k => k * fredholmD pot k) 0 (limUnder (𝓝[≠] 0) fun k => k * fredholmD pot k)

theorem detEntire_of_ne {k : ℂ} (hk : k ≠ 0) : detEntire k = k * fredholmD pot k :=
  Function.update_of_ne hk _ _

theorem differentiable_detEntire : Differentiable ℂ detEntire := by
  have hd : DifferentiableOn ℂ (fun k => k * fredholmD pot k) {0}ᶜ :=
    differentiableOn_id.mul differentiableOn_fredholmD
  intro k
  by_cases hk : k = 0
  · have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds _ one_pos
    have : DifferentiableOn ℂ detEntire (Metric.ball 0 1) := by
      refine differentiableOn_update_limUnder_of_bddAbove hball
        (hd.mono fun z hz => hz.2) ⟨1 + 2 * jostK 3 * potI 3, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact norm_mul_fredholmD_le hz.2 (by simpa using (mem_ball_zero_iff.1 hz.1).le)
    rw [hk]
    exact this.differentiableAt hball
  · have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 k := isOpen_compl_singleton.mem_nhds hk
    refine (hd.differentiableAt hn).congr_of_eventuallyEq ?_
    filter_upwards [hn] with z hz using detEntire_of_ne hz

theorem analyticOrderAt_fredholmD {k : ℂ} (hk : k ≠ 0) :
    analyticOrderAt (fredholmD pot) k = analyticOrderAt detEntire k := by
  have hD : AnalyticAt ℂ (fredholmD pot) k :=
    differentiableOn_fredholmD.analyticAt (isOpen_compl_singleton.mem_nhds hk)
  have h1 : detEntire =ᶠ[𝓝 k] id * fredholmD pot := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hk] with z hz using detEntire_of_ne hz
  rw [analyticOrderAt_congr h1, analyticOrderAt_mul analyticAt_id hD,
    analyticOrderAt_eq_zero.2 (Or.inr (show id k ≠ 0 from hk)), zero_add]

/-- Convergence of the Fredholm series and analyticity of `D`. -/
theorem fredholmD_wellDefined' :
    (∀ k : ℂ, k ≠ 0 → ∀ n : ℕ, Integrable fun x : Fin n → ℝ =>
      Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))) ∧
    (∀ k : ℂ, k ≠ 0 → Summable fun n : ℕ => ‖((n.factorial : ℂ))⁻¹ *
      ∫ x : Fin n → ℝ, Matrix.det (Matrix.of fun i j => kernelK pot k (x i) (x j))‖) ∧
    DifferentiableOn ℂ (fredholmD pot) {0}ᶜ :=
  ⟨fun _ hk n => integrable_det hk n, fun _ hk => summable_fredTerm hk, differentiableOn_fredholmD⟩

/-- The determinant has finitely many zeros in a bounded set. -/
theorem zeroCount_fredholmD_ne_top (h : ∃ k ≠ 0, fredholmD pot k ≠ 0) {S : Set ℂ}
    (hS : Bornology.IsBounded S) (h0 : (0 : ℂ) ∉ S) : zeroCount (fredholmD pot) S ≠ ⊤ := by
  rw [zeroCount_congr (G := detEntire) fun z hz =>
    analyticOrderAt_fredholmD fun h => h0 (h ▸ hz)]
  obtain ⟨k, hk, hD⟩ := h
  exact zeroCount_ne_top differentiable_detEntire
    ⟨k, by rw [detEntire_of_ne hk]; exact mul_ne_zero hk hD⟩ hS

end Froese
