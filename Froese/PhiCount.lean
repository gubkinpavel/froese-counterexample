module

public import Froese.PhiZeros

/-!
# Theorem 1.1: the counting formula (1.5) and the continuity angles
-/

@[expose] public section

noncomputable section

open Filter Topology Complex Set
open scoped ENNReal

namespace Froese

theorem ncard_Icc_prod (a b : ℤ) :
    (Icc a b ×ˢ (univ : Set Bool)).ncard = 2 * (b + 1 - a).toNat := by
  rw [ncard_prod, ← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc, ncard_univ]
  simp [mul_comm]

/-- The index of the last `z_n` not exceeding `x`. -/
def cosN (x : ℝ) : ℤ := ⌊(2 * x + gam) / Real.pi - 1 / 2⌋

theorem le_cosN_iff (n : ℤ) (x : ℝ) : n ≤ cosN x ↔ cosZ n ≤ x := by
  rw [cosN, Int.le_floor, cosZ, le_sub_iff_add_le, le_div_iff₀ Real.pi_pos]
  constructor <;> intro h <;> linarith

theorem cosN_bounds (x : ℝ) : (2 * x + gam) / Real.pi - 3 / 2 ≤ cosN x ∧
    (cosN x : ℝ) ≤ (2 * x + gam) / Real.pi - 1 / 2 := by
  have h1 := Int.floor_le ((2 * x + gam) / Real.pi - 1 / 2)
  have h2 := Int.lt_floor_add_one ((2 * x + gam) / Real.pi - 1 / 2)
  exact ⟨by rw [cosN]; linarith, h1⟩

/-- The zeros of `Φ_V` in the sector with `‖k‖ ≥ R`. -/
def phiLarge (ε R r : ℝ) : Set ℂ :=
  {k ∈ sector r (thetaMinus ε) (thetaPlus ε) \ Metric.ball 0 R | Phi pot k = 0}

theorem finite_phiLarge (ε R r : ℝ) : (phiLarge ε R r).Finite :=
  finite_zeros differentiable_Phi ⟨0, Phi_pot_zero_ne⟩
    ((isBounded_sector r _ _).subset sdiff_subset)

theorem zvar_re_ge {ε r : ℝ} (hε : 0 < ε) (hε' : ε < Real.pi / 4) {k : ℂ}
    (hk : k ∈ sector r (thetaMinus ε) (thetaPlus ε)) :
    ‖k‖ ^ 2 / 5 * Real.cos (2 * ε) ≤ (-k ^ 2 / 5).re := by
  obtain ⟨t, θ, ht, -, h1, h2, rfl⟩ := hk
  unfold thetaMinus at h1
  unfold thetaPlus at h2
  rw [zvar_re, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg ht.le]
  have h3 : Real.cos (2 * ε) ≤ Real.cos (2 * θ + Real.pi) := by
    rw [← Real.cos_abs (2 * θ + Real.pi)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (abs_le.2 ⟨by linarith, by linarith⟩)
  gcongr

theorem lower_half {ε r : ℝ} (hε' : ε < Real.pi / 4) {k : ℂ}
    (hk : k ∈ sector r (thetaMinus ε) (thetaPlus ε)) : k.im < 0 :=
  im_neg_of_mem_sector (by unfold thetaMinus; linarith [Real.pi_pos])
    (by unfold thetaPlus; linarith [Real.pi_pos]) hk

/-- Upper bound: large zeros inject into the set of roots. -/
theorem phiLarge_upper {ε R r : ℝ} {N : ℤ} {root : ℤ → Bool → ℂ} (hε' : ε < Real.pi / 4)
    (hidx : ∀ k ∈ phiLarge ε R r, ∃ p : ℤ × Bool, N ≤ p.1 ∧ -k ^ 2 / 5 = root p.1 p.2)
    (hnorm : ∀ n s, N ≤ n → |‖root n s‖ - (|cosZ n|)| < 1 / 10) :
    ((phiLarge ε R r).ncard : ℝ) ≤
      4 / (5 * Real.pi) * r ^ 2 + 2 * |(1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N| := by
  have hpi := Real.pi_pos
  choose! p hp1 hp2 using hidx
  have h1 : (phiLarge ε R r).ncard ≤
      (Icc N (cosN (r ^ 2 / 5 + 1 / 10)) ×ˢ (univ : Set Bool)).ncard := by
    refine ncard_le_ncard_of_injOn p (fun k hk => ?_) (fun k hk k' hk' h => ?_)
      ((finite_Icc _ _).prod finite_univ)
    · refine ⟨⟨hp1 k hk, (le_cosN_iff _ _).2 ?_⟩, mem_univ _⟩
      have h2 := (abs_lt.1 (hnorm _ (p k).2 (hp1 k hk))).1
      rw [← hp2 k hk, zvar_norm] at h2
      have h3 : ‖k‖ < r := by simpa using sector_subset_ball _ _ _ hk.1.1
      have h4 : ‖k‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3.le 2
      linarith [le_abs_self (cosZ (p k).1)]
    · refine zvar_injOn (lower_half hε' hk.1.1) (lower_half hε' hk'.1.1) ?_
      rw [hp2 k hk, hp2 k' hk', h]
  rw [ncard_Icc_prod] at h1
  have h2 := (cosN_bounds (r ^ 2 / 5 + 1 / 10)).2
  have h3 : (((cosN (r ^ 2 / 5 + 1 / 10) + 1 - N).toNat : ℤ) : ℝ) ≤
      2 / (5 * Real.pi) * r ^ 2 + |(1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N| := by
    rw [Int.toNat_eq_max, Int.cast_max]
    have e : (2 * (r ^ 2 / 5 + 1 / 10) + gam) / Real.pi - 1 / 2 + 1 - N =
        2 / (5 * Real.pi) * r ^ 2 + ((1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N) := by
      field_simp; ring
    refine max_le ?_ (by push_cast; positivity)
    push_cast
    linarith [le_abs_self ((1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N)]
  have h4 : ((phiLarge ε R r).ncard : ℝ) ≤
      2 * (((cosN (r ^ 2 / 5 + 1 / 10) + 1 - N).toNat : ℤ) : ℝ) := by exact_mod_cast h1
  calc _ ≤ _ := h4
    _ ≤ 2 * (2 / (5 * Real.pi) * r ^ 2 + |(1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N|) := by gcongr
    _ = _ := by ring

/-- Lower bound: roots inject into the set of large zeros. -/
theorem phiLarge_lower {ε R r : ℝ} {N N' : ℤ} {root : ℤ → Bool → ℂ} (hε : 0 < ε)
    (hε' : ε < Real.pi / 4) (hR : 0 < R) (hr : 0 < r)
    (hroot : ∀ n s, N ≤ n → cosG (root n s) = 0 ∧ ‖root n s - cosZ n‖ < 1 / 10 ∧
      analyticOrderAt cosG (root n s) = 1)
    (hinj : ∀ n s m t, N ≤ n → N ≤ m → root n s = root m t → n = m ∧ s = t)
    (hnorm : ∀ n s, N ≤ n → |‖root n s‖ - (|cosZ n|)| < 1 / 10) (hNN' : N ≤ N')
    (hN'Y : ∀ n, N' ≤ n → 1 / 10 + 1 / Real.tan (2 * ε) + R ^ 2 / 5 < cosZ n) :
    4 / (5 * Real.pi) * r ^ 2 - 2 * |(-(2 / 5) + gam) / Real.pi - 1 / 2 - N'| ≤
      ((phiLarge ε R r).ncard : ℝ) := by
  have hpi := Real.pi_pos
  have htan : 0 < Real.tan (2 * ε) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hY0 : 1 / 10 < 1 / 10 + 1 / Real.tan (2 * ε) + R ^ 2 / 5 := by
    have : 0 < 1 / Real.tan (2 * ε) := by positivity
    have : 0 < R ^ 2 / 5 := by positivity
    linarith
  have h1 : (Icc N' (cosN (r ^ 2 / 5 - 1 / 5)) ×ˢ (univ : Set Bool)).ncard ≤
      (phiLarge ε R r).ncard := by
    refine ncard_le_ncard_of_injOn (fun p => kOf (root p.1 p.2)) (fun p hp => ?_)
      (fun p hp q hq h => ?_) (finite_phiLarge _ _ _)
    · obtain ⟨⟨hp1, hp2⟩, -⟩ := hp
      have hpN : N ≤ p.1 := hNN'.trans hp1
      obtain ⟨h0, hd, -⟩ := hroot p.1 p.2 hpN
      have hn := abs_lt.1 (hnorm p.1 p.2 hpN)
      have hYp := hN'Y _ hp1
      have hZ := (le_cosN_iff _ _).1 hp2
      rw [abs_of_pos (by linarith : 0 < cosZ p.1)] at hn
      set z := root p.1 p.2
      have hre := (abs_lt.1 ((abs_re_le_norm _).trans_lt hd)).1
      have him := (abs_im_le_norm _).trans_lt hd
      simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at hre him
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have harg : |arg z| < 2 * ε := by
        refine abs_arg_lt (by linarith) (by linarith) (by linarith) (him.trans ?_)
        have h5 : 1 / Real.tan (2 * ε) < z.re := by
          have : 0 ≤ R ^ 2 / 5 := by positivity
          linarith
        rw [div_lt_iff₀ htan] at h5
        linarith
      refine ⟨⟨kOf_mem_sector hz0 hr (by linarith) harg, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, not_lt]
        have h5 : ‖kOf z‖ ^ 2 / 5 = ‖z‖ := by rw [← zvar_norm, zvar_kOf]
        have h6 : 0 < 1 / Real.tan (2 * ε) := by positivity
        exact (pow_le_pow_iff_left₀ hR.le (norm_nonneg _) two_ne_zero).1 (by linarith)
      · rw [Phi_pot, zvar_kOf]; exact h0
    · have h2 : root p.1 p.2 = root q.1 q.2 := by
        rw [← zvar_kOf (root p.1 p.2), ← zvar_kOf (root q.1 q.2)]
        simp only at h
        rw [h]
      obtain ⟨h3, h4⟩ := hinj _ _ _ _ (hNN'.trans hp.1.1)
        (hNN'.trans hq.1.1) h2
      exact Prod.ext h3 h4
  rw [ncard_Icc_prod] at h1
  have h2 := (cosN_bounds (r ^ 2 / 5 - 1 / 5)).1
  have h3 : 2 / (5 * Real.pi) * r ^ 2 - |(-(2 / 5) + gam) / Real.pi - 1 / 2 - N'| ≤
      (((cosN (r ^ 2 / 5 - 1 / 5) + 1 - N').toNat : ℤ) : ℝ) := by
    rw [Int.toNat_eq_max, Int.cast_max]
    have e : (2 * (r ^ 2 / 5 - 1 / 5) + gam) / Real.pi - 3 / 2 + 1 - N' =
        2 / (5 * Real.pi) * r ^ 2 + ((-(2 / 5) + gam) / Real.pi - 1 / 2 - N') := by
      field_simp; ring
    refine le_max_of_le_left ?_
    push_cast
    linarith [neg_abs_le ((-(2 / 5) + gam) / Real.pi - 1 / 2 - N')]
  have h4 : 2 * (((cosN (r ^ 2 / 5 - 1 / 5) + 1 - N').toNat : ℤ) : ℝ) ≤
      ((phiLarge ε R r).ncard : ℝ) := by exact_mod_cast h1
  refine le_trans ?_ h4
  calc _ = 2 * (2 / (5 * Real.pi) * r ^ 2 - |(-(2 / 5) + gam) / Real.pi - 1 / 2 - N'|) := by ring
    _ ≤ _ := by gcongr

/-- The number of large zeros is `4r²/(5π) + O(1)`, and they are simple. -/
theorem phiLarge_count {ε : ℝ} (hε : 0 < ε) (hε' : ε < Real.pi / 4) :
    ∃ R C : ℝ, 0 < R ∧ (∀ r, ∀ k ∈ phiLarge ε R r, analyticOrderAt (Phi pot) k = 1) ∧
      ∀ r : ℝ, 0 < r → |((phiLarge ε R r).ncard : ℝ) - 4 / (5 * Real.pi) * r ^ 2| ≤ C := by
  obtain ⟨N, X, root, hX, hroot, hinj, hall⟩ := cosG_roots
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (2 * ε) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set R := 5 * X / Real.cos (2 * ε) with hR
  have hR1 : 1 ≤ R := by
    rw [hR, le_div_iff₀ hc]; linarith [Real.cos_le_one (2 * ε)]
  -- every large zero corresponds to a root
  have hidx : ∀ r, ∀ k ∈ phiLarge ε R r, ∃ p : ℤ × Bool, N ≤ p.1 ∧ -k ^ 2 / 5 = root p.1 p.2 := by
    rintro r k ⟨⟨hk, hkR⟩, h0⟩
    have h1 : R ≤ ‖k‖ := by simpa using hkR
    have h2 := zvar_re_ge hε hε' hk
    have h3 : X ≤ (-k ^ 2 / 5).re := by
      refine le_trans ?_ h2
      have h4 : R ≤ ‖k‖ ^ 2 := by nlinarith
      calc X = R / 5 * Real.cos (2 * ε) := by rw [hR]; field_simp
        _ ≤ _ := by gcongr
    obtain ⟨n, s, h4, h5⟩ := hall _ h3 (by rw [← Phi_pot]; exact h0)
    exact ⟨(n, s), h4, h5⟩
  have hnorm : ∀ n s, N ≤ n → |‖root n s‖ - (|cosZ n|)| < 1 / 10 := by
    intro n s hn
    have := abs_norm_sub_norm_le (root n s) (cosZ n)
    rw [norm_real, Real.norm_eq_abs] at this
    exact this.trans_lt (hroot n s hn).2.1
  set Y := 1 / 10 + 1 / Real.tan (2 * ε) + R ^ 2 / 5 with hY
  set N' := max N (cosN Y + 1) with hN'
  have hN'Y : ∀ n, N' ≤ n → Y < cosZ n := by
    intro n hn
    by_contra hlt
    have := (le_cosN_iff n Y).2 (not_lt.1 hlt)
    have := (le_max_right N (cosN Y + 1)).trans hn
    omega
  refine ⟨R, 2 * (|(1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N| +
    |(-(2 / 5) + gam) / Real.pi - 1 / 2 - N'|), by linarith, ?_, fun r hr => ?_⟩
  · intro r k hk
    obtain ⟨p, h1, h2⟩ := hidx r k hk
    have h0 : k ≠ 0 := by
      rintro rfl
      have : R ≤ ‖(0 : ℂ)‖ := by simpa using hk.1.2
      rw [norm_zero] at this; linarith
    rw [analyticOrderAt_Phi h0, h2]
    exact (hroot _ _ h1).2.2
  have hupper := phiLarge_upper hε' (hidx r) hnorm
  have hlower := phiLarge_lower hε hε' (by linarith) hr hroot hinj hnorm (le_max_left _ _) hN'Y
  have a1 := abs_nonneg ((1 / 5 + gam) / Real.pi - 1 / 2 + 1 - N)
  have a2 := abs_nonneg ((-(2 / 5) + gam) / Real.pi - 1 / 2 - N')
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Formula (1.5). -/
theorem phi_zeroCount' (ε : ℝ) (hε : 0 < ε) (hε' : ε < Real.arctan (1 / 3)) :
    Differentiable ℂ (Phi pot) ∧ ∃ C : ℝ, ∀ r : ℝ, 0 < r →
      ∃ n : ℕ, zeroCount (Phi pot) (sector r (thetaMinus ε) (thetaPlus ε)) = n ∧
        |(n : ℝ) - 4 / (5 * Real.pi) * r ^ 2| ≤ C := by
  refine ⟨differentiable_Phi, ?_⟩
  obtain ⟨R, C, hR, h1, h2⟩ := phiLarge_count hε (hε'.trans arctan_third_lt)
  have hb := zeroCount_ne_top differentiable_Phi ⟨0, Phi_pot_zero_ne⟩
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := R))
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hb
  refine ⟨C + m, fun r hr => ?_⟩
  set S := sector r (thetaMinus ε) (thetaPlus ε)
  have h3 : zeroCount (Phi pot) (S ∩ Metric.ball 0 R) ≤ m :=
    (zeroCount_mono _ inter_subset_right).trans hm.symm.le
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top m) h3)
  have ham : (a : ℝ) ≤ m := by rw [← ha] at h3; exact_mod_cast h3
  have h4 : zeroCount (Phi pot) (S \ Metric.ball 0 R) = ((phiLarge ε R r).ncard : ℕ∞) :=
    zeroCount_eq_ncard (finite_phiLarge ε R r) fun z hz h0 => h1 r z ⟨hz, h0⟩
  refine ⟨a + (phiLarge ε R r).ncard, ?_, ?_⟩
  · rw [zeroCount_split _ S (Metric.ball 0 R), h4, ← ha]; push_cast; rfl
  · have h5 := abs_le.1 (h2 r hr)
    have h6 : (0 : ℝ) ≤ a := by positivity
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

end Froese
