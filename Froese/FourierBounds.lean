module

public import Froese.PhiCount

/-!
# Two-sided bounds for `V̂` (Lemma 2.1 for two exponentials)

With `h(θ) = (-cos 2θ + 2|sin 2θ|)/20` we have `|V̂(re^{iθ})| ≤ A₀ e^{r²h(θ)}` for all `r`, and
`|V̂(re^{iθ})| ≥ c r⁻⁸ e^{r²h(θ)}` for all radii outside a set of finite length.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Complex Set
open scoped ENNReal

namespace Froese

/-- The indicator of `V̂`. -/
def indV (θ : ℝ) : ℝ := (-Real.cos (2 * θ) + 2 * |Real.sin (2 * θ)|) / 20

/-- The argument of the cosine in (2.2). -/
def cosArg (r θ : ℝ) : ℂ := (r * cexp (θ * I)) ^ 2 / 10 - gam

theorem sq_polar (r θ : ℝ) :
    ((r : ℂ) * cexp (θ * I)) ^ 2 = ((r ^ 2 : ℝ) : ℂ) * cexp ((2 * θ : ℝ) * I) := by
  rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf

theorem cosArg_im (r θ : ℝ) : (cosArg r θ).im = r ^ 2 / 10 * Real.sin (2 * θ) := by
  have : cosArg r θ = ((r ^ 2 / 10 : ℝ) : ℂ) * cexp ((2 * θ : ℝ) * I) - gam := by
    rw [cosArg, sq_polar]; push_cast; ring
  rw [this, sub_im, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, ofReal_im, sub_zero]

theorem cosArg_re (r θ : ℝ) : (cosArg r θ).re = r ^ 2 / 10 * Real.cos (2 * θ) - gam := by
  have : cosArg r θ = ((r ^ 2 / 10 : ℝ) : ℂ) * cexp ((2 * θ : ℝ) * I) - gam := by
    rw [cosArg, sq_polar]; push_cast; ring
  rw [this, sub_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ofReal_re]

theorem norm_fourier_eq (r θ : ℝ) : ‖fourierC pot (r * cexp (θ * I))‖ =
    ampA * Real.exp (-(r ^ 2 / 20 * Real.cos (2 * θ))) * ‖Complex.cos (cosArg r θ)‖ := by
  have : -((r : ℂ) * cexp (θ * I)) ^ 2 / 20 =
      ((-(r ^ 2 / 20) : ℝ) : ℂ) * cexp ((2 * θ : ℝ) * I) := by
    rw [sq_polar]; push_cast; ring
  rw [fourierC_pot, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ampA_pos.le, this,
    Complex.norm_exp, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, neg_mul]
  rfl

theorem exp_indV (r θ : ℝ) : Real.exp (-(r ^ 2 / 20 * Real.cos (2 * θ))) *
    Real.exp |(cosArg r θ).im| = Real.exp (r ^ 2 * indV θ) := by
  rw [cosArg_im, abs_mul, abs_of_nonneg (by positivity), ← Real.exp_add, indV]
  ring_nf

theorem norm_fourier_le (r θ : ℝ) :
    ‖fourierC pot (r * cexp (θ * I))‖ ≤ ampA * Real.exp (r ^ 2 * indV θ) := by
  rw [norm_fourier_eq, ← exp_indV, ← mul_assoc]
  have := ampA_pos
  gcongr
  exact norm_cos_le _

/-- `|cos u| ≥ |sinh (Im u)|`, and hence `|cos u| ≥ e^{|Im u|}/4` for `|Im u| ≥ 1`. -/
theorem norm_cos_ge_of_im {u : ℂ} (h : 1 ≤ |u.im|) :
    1 / 4 * Real.exp |u.im| ≤ ‖Complex.cos u‖ := by
  have e1 : ‖cexp (u * I)‖ = Real.exp (-u.im) := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (-u * I)‖ = Real.exp u.im := by rw [Complex.norm_exp]; simp
  have h1 := norm_sub_norm_le (cexp (u * I)) (-cexp (-u * I))
  have h2 := norm_sub_norm_le (cexp (-u * I)) (-cexp (u * I))
  rw [sub_neg_eq_add, norm_neg, e1, e2] at h1
  rw [sub_neg_eq_add, norm_neg, e1, e2, add_comm] at h2
  have h3 : Real.exp |u.im| - Real.exp (-|u.im|) ≤ ‖cexp (u * I) + cexp (-u * I)‖ := by
    rcases abs_cases u.im with ⟨h4, -⟩ | ⟨h4, -⟩
    · rw [h4]; exact h2
    · rw [h4, neg_neg]; exact h1
  have h5 : Real.exp (-|u.im|) ≤ 1 / 2 * Real.exp |u.im| := by
    have h6 : (2 : ℝ) ≤ Real.exp |u.im| := by linarith [Real.add_one_le_exp |u.im|]
    have h7 : Real.exp (-|u.im|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  rw [Complex.cos, norm_div, norm_ofNat]
  linarith

/-- The lower bound (2.1) for the cosine; `z_n` are the zeros of `cos(2z + γ)`. -/
theorem norm_cos_ge (u : ℂ) : ∃ n : ℤ, |u.re - Real.pi * (n + 1 / 2)| ≤ Real.pi / 2 ∧
    1 / 8 * Real.exp |u.im| * min 1 ‖u - (Real.pi * (n + 1 / 2) : ℝ)‖ ≤ ‖Complex.cos u‖ := by
  obtain ⟨n, hn⟩ := exists_near_cosZ ((u.re - gam) / 2)
  set w := (u - (Real.pi * (n + 1 / 2) : ℝ)) / 2 with hw
  have hwre : w.re = (u.re - gam) / 2 - cosZ n := by
    have : w = ((1 / 2 : ℝ) : ℂ) * (u - (Real.pi * (n + 1 / 2) : ℝ)) := by
      rw [hw]; push_cast; ring
    rw [this, re_ofReal_mul, sub_re, ofReal_re, cosZ]; ring
  have hcos : ‖Complex.cos u‖ = ‖Complex.sin (2 * w)‖ := by
    rw [← norm_cos_eq_norm_sin n w]
    congr 2
    rw [hw, cosZ]; push_cast; ring
  refine ⟨n, ?_, ?_⟩
  · have : u.re - Real.pi * (n + 1 / 2) = 2 * w.re := by rw [hwre, cosZ]; ring
    rw [this, abs_mul, abs_two, hwre]; linarith
  · rcases le_total 1 |u.im| with h | h
    · refine le_trans ?_ (norm_cos_ge_of_im h)
      calc _ ≤ 1 / 8 * Real.exp |u.im| * 1 := by gcongr; exact min_le_left _ _
        _ ≤ _ := by have := Real.exp_pos |u.im|; linarith
    · have h1 := norm_le_norm_sin (w := w) (by rw [hwre]; exact hn)
      have h2 : ‖u - (Real.pi * (n + 1 / 2) : ℝ)‖ = 2 * ‖w‖ := by
        rw [hw, norm_div, norm_ofNat]; ring
      have h3 : Real.exp |u.im| ≤ 4 := by
        have := Real.exp_one_lt_d9
        exact (Real.exp_le_exp.2 h).trans (by linarith)
      rw [hcos]
      calc _ ≤ 1 / 8 * 4 * (2 * ‖w‖) := by
            gcongr
            rw [h2]; exact min_le_right _ _
        _ = ‖w‖ := by ring
        _ ≤ _ := h1

/-! ### The exceptional set -/

/-- The radii `r` with `r²/10` close to the modulus of the zero `π(n + 1/2) + γ`. -/
def excN (n : ℤ) : Set ℝ :=
  {r | 0 < r ∧ |r ^ 2 / 10 - (|Real.pi * (n + 1 / 2) + gam|)| < ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹}

/-- The exceptional set. -/
def excE : Set ℝ := ⋃ n : ℤ, excN n

theorem isOpen_excN (n : ℤ) : IsOpen (excN n) := by
  have : IsOpen {r : ℝ | |r ^ 2 / 10 - (|Real.pi * (n + 1 / 2) + gam|)| <
      ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹} := isOpen_lt (by fun_prop) continuous_const
  exact isOpen_Ioi.inter this

theorem volume_excN_le (n : ℤ) : volume (excN n) ≤ ENNReal.ofReal (5 * (1 + (n : ℝ) ^ 2)⁻¹) := by
  refine (Real.volume_le_diam _).trans (Metric.ediam_le fun r hr s hs => ?_)
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < (1 + (n : ℝ) ^ 2)⁻¹ := by positivity
  obtain ⟨r0, r1⟩ := hr
  obtain ⟨s0, s1⟩ := hs
  rw [← inv_pow, abs_lt] at r1 s1
  rw [Real.dist_eq]
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h1 : |r ^ 2 - s ^ 2| ≤ 20 * (1 + (n : ℝ) ^ 2)⁻¹ ^ 2 := by
    rw [abs_le]; constructor <;> linarith [r1.1, r1.2, s1.1, s1.2]
  have h2 : (r - s) ^ 2 ≤ |r ^ 2 - s ^ 2| := by
    have : r ^ 2 - s ^ 2 = (r - s) * (r + s) := by ring
    rw [this, abs_mul, ← sq_abs (r - s), sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le, abs_of_pos (by linarith : 0 < r + s)]
    constructor <;> linarith
  nlinarith

theorem summable_exc : Summable fun n : ℤ => 5 * (1 + (n : ℝ) ^ 2)⁻¹ := by
  apply Summable.mul_left
  have h1 : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have : 0 < (n : ℝ) ^ 2 := by positivity
    simp only [hn, ite_false, add_zero, one_div]
    gcongr
    linarith

theorem volume_excE : volume excE ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ ((measure_iUnion_le _).trans (tsum_le_tsum volume_excN_le))
  exact summable_exc.tsum_ofReal_ne_top

theorem measurableSet_excE : MeasurableSet excE := (isOpen_iUnion isOpen_excN).measurableSet

/-- The lower bound for `V̂` outside the exceptional set. -/
theorem norm_fourier_ge {r : ℝ} (hr : 1 ≤ r) (hE : r ∉ excE) (θ : ℝ) :
    ampA / 800 * (r ^ 8)⁻¹ * Real.exp (r ^ 2 * indV θ) ≤ ‖fourierC pot (r * cexp (θ * I))‖ := by
  have hA := ampA_pos
  have hpi := Real.pi_gt_three
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  obtain ⟨n, h1, h2⟩ := norm_cos_ge (cosArg r θ)
  have hgam : |gam| ≤ Real.pi := by rw [gam, abs_neg]; exact Complex.abs_arg_le_pi _
  have hn : |(n : ℝ)| ≤ 3 * r ^ 2 := by
    have h3 : |(cosArg r θ).re| ≤ r ^ 2 / 10 + Real.pi := by
      rw [cosArg_re]
      refine (abs_sub _ _).trans (add_le_add ?_ hgam)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 2 / 10)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h3
    rw [abs_le]
    constructor <;> nlinarith
  have hδ : (100 * r ^ 8)⁻¹ ≤ ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ := by
    gcongr
    have h3 : (n : ℝ) ^ 2 ≤ (3 * r ^ 2) ^ 2 := sq_le_sq.2 (hn.trans (le_abs_self _))
    have h4 : 1 + (n : ℝ) ^ 2 ≤ 10 * r ^ 4 := by nlinarith
    calc (1 + (n : ℝ) ^ 2) ^ 2 ≤ (10 * r ^ 4) ^ 2 := by gcongr
      _ = _ := by ring
  have hdist : ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ ≤ ‖cosArg r θ - (Real.pi * (n + 1 / 2) : ℝ)‖ := by
    have h3 : r ∉ excN n := fun h => hE (mem_iUnion.2 ⟨n, h⟩)
    have h4 : ((1 + (n : ℝ) ^ 2) ^ 2)⁻¹ ≤ |r ^ 2 / 10 - (|Real.pi * (n + 1 / 2) + gam|)| := by
      by_contra h5
      exact h3 ⟨by linarith, not_le.1 h5⟩
    refine h4.trans ?_
    have h5 : cosArg r θ - (Real.pi * (n + 1 / 2) : ℝ) =
        (r * cexp (θ * I)) ^ 2 / 10 - ((Real.pi * (n + 1 / 2) + gam : ℝ) : ℂ) := by
      rw [cosArg]; push_cast; ring
    have h6 : ‖((r : ℂ) * cexp (θ * I)) ^ 2 / 10‖ = r ^ 2 / 10 := by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by linarith), norm_ofNat]
    have h7 := abs_norm_sub_norm_le (((r : ℂ) * cexp (θ * I)) ^ 2 / 10)
      ((Real.pi * (n + 1 / 2) + gam : ℝ) : ℂ)
    rwa [h6, norm_real, Real.norm_eq_abs, ← h5] at h7
  have hmin : (100 * r ^ 8)⁻¹ ≤ min 1 ‖cosArg r θ - (Real.pi * (n + 1 / 2) : ℝ)‖ := by
    refine le_min (inv_le_one_of_one_le₀ ?_) (hδ.trans hdist)
    have : 1 ≤ r ^ 8 := one_le_pow₀ hr
    linarith
  rw [norm_fourier_eq, ← exp_indV]
  calc _ = ampA * Real.exp (-(r ^ 2 / 20 * Real.cos (2 * θ))) *
        (1 / 8 * Real.exp |(cosArg r θ).im| * (100 * r ^ 8)⁻¹) := by
          rw [mul_inv]; ring
    _ ≤ ampA * Real.exp (-(r ^ 2 / 20 * Real.cos (2 * θ))) *
        (1 / 8 * Real.exp |(cosArg r θ).im| *
          min 1 ‖cosArg r θ - (Real.pi * (n + 1 / 2) : ℝ)‖) := by gcongr
    _ ≤ _ := by gcongr

end Froese
