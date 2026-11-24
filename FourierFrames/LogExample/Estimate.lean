/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import FourierFrames.LogExample.Points

/-!
# The potential estimate for the log example

* §4  the potential estimate `U(z) = π Im z + κ Re z + O(1)` for `Im z ≥ 0`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace FF

/-! ## §4  The potential estimate -/

/-- `W(t) = M(t) - t` where `M = ∫_0^t m`. -/
def logW (t : ℝ) : ℝ := OCS.multPrim logDensity t - t

/-- `W` is Lipschitz with `W' = m - 1` a.e. -/
theorem logW_lipschitz : LipschitzWith 19 logW := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y with H
  · rw [dist_comm, dist_comm x y]; exact H y x (le_of_not_ge hxy)
  obtain ⟨h1, h2⟩ := OCS.multPrim_sub_bounds isMultWeight_logDensity hxy
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonpos (by linarith : x - y ≤ 0), abs_le]
  unfold logW
  push_cast
  constructor <;> nlinarith

theorem abs_log_sub_log_le {a b c : ℝ} (hc : 1 ≤ c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / c := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have hb0 : 0 < b := by linarith
  have h1 : Real.log a - Real.log b = Real.log (a / b) := (Real.log_div (by linarith) hb0.ne').symm
  have h2 : 0 ≤ Real.log (a / b) := Real.log_nonneg ((one_le_div hb0).2 hab)
  have h3 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < a) hb0)
  rw [h1, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
  calc Real.log (a / b) ≤ a / b - 1 := h3
    _ = (a - b) / b := by field_simp
    _ ≤ (a - b) / c := div_le_div_of_nonneg_left (by linarith) (by linarith) hb

theorem abs_posLog_abs_sub_le {x y c : ℝ} (hc : 1 ≤ c) (hx : c ≤ |x|) (hy : c ≤ |y|) :
    |(Real.posLog |x| - Real.posLog |y|)| ≤ |x - y| / c := by
  have hx1 : Real.posLog |x| = Real.log |x| := Real.posLog_eq_log (by rw [abs_abs]; linarith)
  have hy1 : Real.posLog |y| = Real.log |y| := Real.posLog_eq_log (by rw [abs_abs]; linarith)
  rw [hx1, hy1]
  refine (abs_log_sub_log_le hc hx hy).trans ?_
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) (by linarith)

theorem logW_logPt (j : ℤ) :
    logW (logPt j) = -(Real.posLog |((j : ℝ) - 1)| + Real.posLog |(j : ℝ)|) / 2 := by
  unfold logW
  rw [multPrim_logDensity_logPt]
  unfold logPt logLam
  push_cast
  ring

theorem abs_logW_sub_le {s t D : ℝ} (h : ∀ u ∈ Set.uIcc s t, |logDensity u - 1| ≤ D) :
    |logW t - logW s| ≤ D * |t - s| := by
  have h1 : logW t - logW s = ∫ u in s..t, (logDensity u - 1) := by
    unfold logW
    rw [intervalIntegral.integral_sub (isMultWeight_logDensity.intervalIntegrable s t)
      intervalIntegrable_const, ← OCS.multPrim_sub_eq isMultWeight_logDensity]
    simp; ring
  rw [h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_)
  rw [Real.norm_eq_abs]
  exact h u (Set.uIoc_subset_uIcc hu)

theorem abs_logW_le (t : ℝ) : |logW t| ≤ 19 * |t| := by
  have := logW_lipschitz.dist_le_mul t 0
  have h0 : logW 0 = 0 := by simp [logW, OCS.multPrim_zero]
  simpa [Real.dist_eq, h0] using this

theorem logPt_sub_logPt_le (j : ℤ) : logPt (j + 1) - logPt j ≤ 17 / 10 := by
  rw [logPt_succ_sub]
  have := (logGap_bounds (j - 1)).2
  have := (logGap_bounds j).2
  linarith

/-- `δ_j = p_j - j`. -/
theorem logPt_sub_int (j : ℤ) :
    logPt j - j = (Real.posLog |((j : ℝ) - 1)| + Real.posLog |(j : ℝ)|) / 2 := by
  unfold logPt logLam
  push_cast
  ring

theorem log_two_add_le {J : ℝ} (hJ : 0 ≤ J) : Real.log (2 + J) ≤ J / 4 + 9 / 10 := by
  have h4 : Real.log 4 < 7 / 5 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := LogEx.log_two_lt
    linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (2 + J) / 4 by positivity)
  have : Real.log ((2 + J) / 4) = Real.log (2 + J) - Real.log 4 :=
    Real.log_div (by positivity) (by norm_num)
  linarith

theorem posLog_abs_le_log {x J : ℝ} (hx : |x| ≤ J + 1) : Real.posLog |x| ≤ Real.log (2 + J) := by
  have h1 : Real.posLog |x| ≤ Real.log (1 + |x|) := Real.posLog_le_log_one_add (abs_nonneg x)
  exact h1.trans (Real.log_le_log (by positivity) (by linarith))

/-- First term of `rho_big`: `W` is nearly constant on `[p_j, t]`. -/
private theorem rho_T1 {j : ℤ} {t : ℝ} (hJ7 : 7 ≤ |(j : ℝ)|) (hp : |(j : ℝ)| / 2 ≤ |logPt j|)
    (hd : 0 ≤ t - logPt j ∧ t - logPt j ≤ 17 / 10) :
    |logW t - logW (logPt j)| ≤ 7480 / |(j : ℝ)| := by
  set J : ℝ := |(j : ℝ)|
  have hJ0 : 0 < J := by linarith
  have hmid : ∀ u ∈ Set.uIcc (logPt j) t, |logDensity u - 1| ≤ 4400 / J := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith [hd.1])] at hu
    have hu1 : J / 4 ≤ |u| := by
      have : |logPt j| ≤ |u| + |u - logPt j| := by
        have := abs_sub_abs_le_abs_sub (logPt j) u
        rw [abs_sub_comm] at this
        linarith [abs_sub_abs_le_abs_sub (logPt j) u]
      have h3 : |u - logPt j| ≤ 17 / 10 := by
        rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      linarith
    refine (abs_logDensity_sub_one_le u).trans ?_
    rw [div_le_div_iff₀ (by positivity) hJ0]
    nlinarith [abs_nonneg u]
  have := abs_logW_sub_le hmid
  rw [abs_of_nonneg hd.1] at this
  calc _ ≤ 4400 / J * (t - logPt j) := this
    _ ≤ 4400 / J * (17 / 10) := by gcongr; exact hd.2
    _ = 7480 / J := by ring

/-- Third term of `rho_big`: `log⁺|t|` is nearly constant on `[p_j, t]`. -/
private theorem rho_T3 {j : ℤ} {t : ℝ} (hJ7 : 7 ≤ |(j : ℝ)|) (hp : |(j : ℝ)| / 2 ≤ |logPt j|)
    (hd : 0 ≤ t - logPt j ∧ t - logPt j ≤ 17 / 10) :
    |(Real.posLog |t| - Real.posLog |logPt j|)| ≤ 68 / 10 / |(j : ℝ)| := by
  set J : ℝ := |(j : ℝ)|
  have hJ0 : 0 < J := by linarith
  have ht1 : J / 4 ≤ |t| := by
    have h3 : |t - logPt j| ≤ 17 / 10 := by
      rw [abs_of_nonneg hd.1]; exact hd.2
    have := abs_sub_abs_le_abs_sub (logPt j) t
    rw [abs_sub_comm] at this
    linarith [abs_sub_comm t (logPt j)]
  have := abs_posLog_abs_sub_le (x := t) (y := logPt j) (c := J / 4) (by linarith) ht1
    (by linarith)
  refine this.trans ?_
  rw [abs_of_nonneg hd.1]
  rw [div_le_div_iff₀ (by positivity) hJ0]
  nlinarith

/-- Second term of `rho_big`: `log⁺|p_j| + W(p_j)` is small. -/
private theorem rho_T2 {j : ℤ} {L : ℝ} (hJ7 : 7 ≤ |(j : ℝ)|) (hp : |(j : ℝ)| / 2 ≤ |logPt j|)
    (hδ0 : 0 ≤ logPt j - j) (hδ1 : logPt j - j ≤ L) :
    |(Real.posLog |logPt j| + logW (logPt j))| ≤ (2 * L + 1) / |(j : ℝ)| := by
  set J : ℝ := |(j : ℝ)| with hJ
  have hJ0 : 0 < J := by linarith
  set δ : ℝ := logPt j - j
  rw [logW_logPt]
  have h1 := abs_posLog_abs_sub_le (x := logPt j) (y := (j : ℝ)) (c := J / 2) (by linarith) hp
    (by rw [← hJ]; linarith)
  have h2 := abs_posLog_abs_sub_le (x := (j : ℝ)) (y := (j : ℝ) - 1) (c := J - 1) (by linarith)
    (by rw [← hJ]; linarith) (by
      have := abs_sub_abs_le_abs_sub (j : ℝ) 1
      have : |(j : ℝ)| - 1 ≤ |(j : ℝ) - 1| := by
        have := abs_sub_abs_le_abs_sub (1 : ℝ) (-(j : ℝ) + 1 - 1 + 0)
        have h6 : |(j : ℝ)| ≤ |(j : ℝ) - 1| + 1 := by
          have := abs_add_le ((j : ℝ) - 1) 1
          simpa using this
        linarith
      linarith)
  have e1 : logPt j - (j : ℝ) = δ := rfl
  rw [e1] at h1
  rw [abs_of_nonneg hδ0] at h1
  have h1' : |(Real.posLog |logPt j| - Real.posLog |(j : ℝ)|)| ≤ 2 * L / J := by
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hJ0]
    nlinarith
  have h2' : |(Real.posLog |(j : ℝ)| - Real.posLog |((j : ℝ) - 1)|)| ≤ 2 / J := by
    refine h2.trans ?_
    have : |(j : ℝ) - ((j : ℝ) - 1)| = 1 := by simp
    rw [this, div_le_div_iff₀ (by linarith) hJ0]
    linarith
  have hsplit : Real.posLog |logPt j| + -(Real.posLog |((j : ℝ) - 1)| + Real.posLog |(j : ℝ)|) / 2 =
      (Real.posLog |logPt j| - Real.posLog |(j : ℝ)|) +
        (Real.posLog |(j : ℝ)| - Real.posLog |((j : ℝ) - 1)|) / 2 := by ring
  rw [hsplit]
  calc _ ≤ |(Real.posLog |logPt j| - Real.posLog |(j : ℝ)|)| +
        |(Real.posLog |(j : ℝ)| - Real.posLog |((j : ℝ) - 1)|) / 2| := abs_add_le _ _
    _ ≤ 2 * L / J + (2 / J) / 2 := by
        gcongr
        rw [abs_div, abs_two]
        gcongr
    _ = (2 * L + 1) / J := by ring

theorem rho_big {j : ℤ} (hj : 7 ≤ |(j : ℝ)|) {t : ℝ} (ht : t ∈ Ico (logPt j) (logPt (j + 1))) :
    |(logW t + Real.posLog |t|)| ≤ (7488 + 2 * Real.log (2 + |(j : ℝ)|)) / |(j : ℝ)| := by
  set J : ℝ := |(j : ℝ)| with hJ
  have hJ0 : 0 < J := by linarith
  set L : ℝ := Real.log (2 + J)
  have hLle : L ≤ J / 4 + 9 / 10 := log_two_add_le hJ0.le
  have hj1 : |((j : ℝ) - 1)| ≤ J + 1 := by
    have := abs_sub (j : ℝ) 1
    simpa [hJ] using this
  have hδ := logPt_sub_int j
  have ha0 := Real.posLog_nonneg (x := |((j : ℝ) - 1)|)
  have hb0 := Real.posLog_nonneg (x := |(j : ℝ)|)
  have ha1 : Real.posLog |((j : ℝ) - 1)| ≤ L := posLog_abs_le_log hj1
  have hb1 : Real.posLog |(j : ℝ)| ≤ L := posLog_abs_le_log (by linarith)
  set δ : ℝ := logPt j - j with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ L := by rw [hδ]; linarith
  -- size of `p_j`
  have hp : J / 2 ≤ |logPt j| := by
    have e : logPt j = j + δ := by rw [hδdef]; ring
    rcases le_or_gt 0 (j : ℝ) with h | h
    · rw [e, abs_of_nonneg (by linarith)]
      have : J = j := by rw [hJ, abs_of_nonneg h]
      linarith
    · have : J = -j := by rw [hJ, abs_of_neg h]
      rw [e, abs_of_nonpos (by linarith)]
      linarith
  have hd : 0 ≤ t - logPt j ∧ t - logPt j ≤ 17 / 10 := by
    have := logPt_sub_logPt_le j
    constructor <;> linarith [ht.1, ht.2]
  have T1 := rho_T1 hj hp hd
  have T3 := rho_T3 hj hp hd
  have T2 := rho_T2 hj hp hδ0 hδ1
  have hsum : logW t + Real.posLog |t| = (logW t - logW (logPt j)) +
      (Real.posLog |logPt j| + logW (logPt j)) +
        (Real.posLog |t| - Real.posLog |logPt j|) := by ring
  rw [hsum]
  calc _ ≤ |(logW t - logW (logPt j)) + (Real.posLog |logPt j| + logW (logPt j))| +
        |(Real.posLog |t| - Real.posLog |logPt j|)| := abs_add_le _ _
    _ ≤ |logW t - logW (logPt j)| + |(Real.posLog |logPt j| + logW (logPt j))| +
        |(Real.posLog |t| - Real.posLog |logPt j|)| := by
          gcongr; exact abs_add_le _ _
    _ ≤ 7480 / J + (2 * L + 1) / J + 68 / 10 / J := by gcongr
    _ = (7488 + 2 * L) / J - 1 / 5 / J := by ring
    _ ≤ (7488 + 2 * L) / J := by
        have : 0 ≤ 1 / 5 / J := by positivity
        linarith


theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  linarith


/-- `W(t) = -log⁺|t| + ρ(t)` with `|ρ(t)| ≤ C_ρ min(|t|, (1+|t|)^{-1/2})`. -/
theorem abs_logW_add_posLog_le : ∃ Cρ : ℝ, ∀ t : ℝ,
    |logW t + Real.posLog (|t|)| ≤ Cρ * min |t| (1 / Real.sqrt (1 + |t|)) := by
  refine ⟨8000, fun t ↦ ?_⟩
  have hq0 : 0 < Real.sqrt (1 + |t|) := Real.sqrt_pos.2 (by positivity)
  set q : ℝ := Real.sqrt (1 + |t|)
  have hq2 : q ^ 2 = 1 + |t| := Real.sq_sqrt (by positivity)
  rcases le_or_gt |t| 1 with h1 | h1
  · -- small `t`
    have hp : Real.posLog |t| = 0 := by
      rw [Real.posLog_abs]; exact (Real.posLog_eq_zero_iff t).2 h1
    rw [hp, add_zero]
    have hq1 : q ≤ 2 := by nlinarith [abs_nonneg t]
    have hmin : |t| / 2 ≤ min |t| (1 / q) := by
      refine le_min (by linarith [abs_nonneg t]) ?_
      rw [le_div_iff₀ hq0]; nlinarith [abs_nonneg t]
    calc |logW t| ≤ 19 * |t| := abs_logW_le t
      _ ≤ 8000 * (|t| / 2) := by nlinarith [abs_nonneg t]
      _ ≤ _ := by gcongr
  · have hmin : min |t| (1 / q) = 1 / q := by
      refine min_eq_right ?_
      have : 1 / q ≤ 1 := by
        rw [div_le_one hq0]; nlinarith
      linarith
    rw [hmin, mul_one_div, le_div_iff₀ hq0]
    obtain ⟨hj1, hj2⟩ := logIdx_spec t
    set j := logIdx t
    have ht : t ∈ Ico (logPt j) (logPt (j + 1)) := ⟨hj1, hj2⟩
    have h5 := one_add_abs_le_of_mem ht
    rcases le_or_gt 7 |(j : ℝ)| with hJ | hJ
    · have hb := rho_big hJ ht
      set J : ℝ := |(j : ℝ)|
      have hJ0 : 0 < J := by linarith
      set s : ℝ := Real.sqrt J
      have hs0 : 0 < s := Real.sqrt_pos.2 hJ0
      have hs2 : s ^ 2 = J := Real.sq_sqrt hJ0.le
      have hs26 : 2.6 ≤ s := by nlinarith
      have hqs : q ≤ 5 / 2 * s := by nlinarith
      have hL : Real.log (2 + J) ≤ 3 * s := by
        have h1 := log_le_two_sqrt (show 0 < 2 + J by linarith)
        have hr0 : 0 ≤ Real.sqrt (2 + J) := Real.sqrt_nonneg _
        have hr2 : Real.sqrt (2 + J) ^ 2 = 2 + J := Real.sq_sqrt (by linarith)
        have : Real.sqrt (2 + J) ≤ 3 / 2 * s := by nlinarith
        linarith
      calc |(logW t + Real.posLog |t|)| * q ≤ ((7488 + 2 * Real.log (2 + J)) / J) * q :=
            mul_le_mul_of_nonneg_right hb hq0.le
        _ ≤ ((7488 + 6 * s) / s ^ 2) * (5 / 2 * s) := by
            rw [hs2]
            have hn : 7488 + 2 * Real.log (2 + J) ≤ 7488 + 6 * s := by linarith
            rw [← hs2] at hn ⊢
            exact mul_le_mul (div_le_div_of_nonneg_right hn (by positivity)) hqs hq0.le
              (by positivity)
        _ = (7488 + 6 * s) * (5 / 2) / s := by field_simp
        _ ≤ 8000 := by
            rw [div_le_iff₀ hs0]; nlinarith
    · have hq35 : q ≤ 7 := by nlinarith [abs_nonneg (j : ℝ)]
      have h1 := abs_logW_le t
      have h2 : Real.posLog |t| ≤ |t| := by
        have := Real.posLog_le_abs |t|
        rwa [abs_abs] at this
      have : |(logW t + Real.posLog |t|)| ≤ 20 * |t| := by
        calc _ ≤ |logW t| + abs (Real.posLog |t|) := abs_add_le _ _
          _ ≤ 19 * |t| + |t| := by
              rw [abs_of_nonneg (Real.posLog_nonneg (x := |t|))]; linarith
          _ = 20 * |t| := by ring
      calc |(logW t + Real.posLog |t|)| * q ≤ (20 * 39) * 7 :=
            mul_le_mul (this.trans (by linarith)) hq35 hq0.le (by norm_num)
        _ ≤ 8000 := by norm_num

/-- `κ = ∫_{|t|>1} (m(t) - 1)/t dt` (absolutely convergent). -/
def logKappa : ℝ :=
  ∫ t : ℝ, (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * ((logDensity t - 1) / t)

theorem integrable_logKappa :
    Integrable (fun t : ℝ ↦ (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * ((logDensity t - 1) / t)) := by
  have hmeas : Measurable
      (fun t : ℝ ↦ (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * ((logDensity t - 1) / t)) :=
    (measurable_const.sub (measurable_one.indicator measurableSet_Icc)).mul
      ((measurable_logDensity.sub measurable_const).div measurable_id)
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 2200) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases h : t ∈ Icc (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem h, Pi.one_apply, sub_self, zero_mul, norm_zero,
      Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, inv_nonneg]
    positivity
  · rw [Set.indicator_of_notMem h]
    have ht : 1 < |t| := by
      simp only [mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    have h1 := abs_logDensity_sub_one_le t
    rw [sub_zero, one_mul, Real.norm_eq_abs, abs_div]
    calc |logDensity t - 1| / |t| ≤ (1100 / (1 + |t|)) / |t| := by gcongr
      _ ≤ 2200 * (1 + t ^ 2)⁻¹ := by
        have e : 2200 * (1 + t ^ 2)⁻¹ = 2200 / (1 + t ^ 2) := by ring
        rw [div_div, e, div_le_div_iff₀ (by positivity) (by positivity)]
        have : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [this]
        nlinarith [sq_nonneg (|t| - 1)]

/-- The model computation: for `m ≡ 1`, `U(z) = π |Im z|`. -/
theorem multU_model {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, OCS.multUIntegrand (fun _ ↦ 1) z t = Real.pi * z.im := by
  set f := OCS.multUIntegrand (fun _ ↦ (1 : ℝ)) z with hf
  have hint : Integrable f :=
    OCS.integrable_multUIntegrand (a := 1) (b := 1)
      ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ z
  have hlim := intervalIntegral_tendsto_integral hint (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, f t) atTop (𝓝 (Real.pi * z.im)) := by
    refine (LogEx.tendsto_integral_log_norm_sub (x := z.re) hz).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R _
    have hφ1 : ∀ t : ℝ, Real.log ‖(t : ℂ) - z‖ = Real.log ((t - z.re) ^ 2 + z.im ^ 2) / 2 := by
      intro t
      have h := OCS.norm_ofReal_sub_sq z t
      rw [norm_sub_rev] at h
      rw [← h, Real.log_pow]; push_cast; ring
    have hD : ∀ t : ℝ, 0 < (t - z.re) ^ 2 + z.im ^ 2 := fun t ↦ by positivity
    have i1 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) - z‖) volume (-R) R :=
      OCS.intervalIntegrable_log_norm_sub z (-R) R
    have i2 : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖(t : ℂ) - 0‖) volume (-R) R :=
      OCS.intervalIntegrable_log_norm_sub 0 (-R) R
    have i3 : IntervalIntegrable (fun t : ℝ ↦ (1 - (Icc (-1 : ℝ) 1).indicator 1 t) * t⁻¹) volume
        (-R) R := OCS.intervalIntegrable_one_sub_indicator_mul_inv (-R) R
    have h1 : ∫ t in (-R)..R, f t = ∫ t in (-R)..R, ((Real.log ‖(t : ℂ) - z‖ -
        Real.log ‖(t : ℂ) - 0‖) + z.re * ((1 - (Icc (-1 : ℝ) 1).indicator 1 t) * t⁻¹)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [OCS.multUIntegrand_ae_eq (m := fun _ ↦ (1 : ℝ)) z] with t ht _
      rw [hf]; refine ht.trans ?_; ring
    rw [h1, intervalIntegral.integral_add (i1.sub i2) (i3.const_mul _),
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      LogEx.integral_oddpart, mul_zero, add_zero]
    have h2 : ∫ t in (-R)..R, Real.log ‖(t : ℂ) - z‖ =
        (LogEx.logPrimD z.re z.im R - LogEx.logPrimD z.re z.im (-R)) / 2 := by
      have : ∫ t in (-R)..R, Real.log ‖(t : ℂ) - z‖ =
          ∫ t in (-R)..R, (Real.log ((t - z.re) ^ 2 + z.im ^ 2) / 2) :=
        intervalIntegral.integral_congr fun t _ ↦ hφ1 t
      have hcont : Continuous (fun t : ℝ ↦ Real.log ((t - z.re) ^ 2 + z.im ^ 2)) :=
        Continuous.log (by fun_prop) (fun t ↦ (hD t).ne')
      rw [this, intervalIntegral.integral_div,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ LogEx.hasDerivAt_logPrimD hz t)
          (hcont.intervalIntegrable _ _)]
    have h3 : ∫ t in (-R)..R, Real.log ‖(t : ℂ) - 0‖ = 2 * R * Real.log R - 2 * R := by
      have : ∫ t in (-R)..R, Real.log ‖(t : ℂ) - 0‖ = ∫ t in (-R)..R, Real.log t := by
        apply intervalIntegral.integral_congr
        intro t _
        simp [Real.log_abs]
      rw [this, integral_log, Real.log_neg_eq_log]; ring
    rw [h2, h3]
  exact tendsto_nhds_unique hlim hlim2

theorem integrable_log_mul_sub_one (z : ℂ) :
    Integrable (fun t : ℝ ↦ Real.log ‖1 - z / t‖ * (logDensity t - 1)) := by
  have h1 := OCS.integrable_multUIntegrand isMultWeight_logDensity z
  have h2 : Integrable (OCS.multUIntegrand (fun _ ↦ 1) z) :=
    OCS.integrable_multUIntegrand (a := 1) (b := 1)
      ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ z
  have h3 := integrable_logKappa.const_mul z.re
  refine ((h1.sub h2).sub h3).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply]
  unfold OCS.multUIntegrand
  rw [Complex.div_ofReal_re]
  ring

/-- `U(z) = π Im z + κ Re z + V(z)` for `Im z > 0`, `V(z) = ∫ log|1 - z/t| (m(t) - 1) dt`. -/
theorem multU_logDensity_eq {z : ℂ} (hz : 0 < z.im) :
    OCS.multU logDensity 0 z = Real.pi * z.im + logKappa * z.re +
      ∫ t : ℝ, Real.log ‖1 - z / t‖ * (logDensity t - 1) := by
  have hpt : ∀ t : ℝ, OCS.multUIntegrand logDensity z t = OCS.multUIntegrand (fun _ ↦ 1) z t +
      (Real.log ‖1 - z / t‖ * (logDensity t - 1) +
        z.re * ((1 - (Icc (-1 : ℝ) 1).indicator 1 t) * ((logDensity t - 1) / t))) := by
    intro t
    unfold OCS.multUIntegrand
    rw [Complex.div_ofReal_re]
    ring
  have h1 : Integrable (OCS.multUIntegrand (fun _ ↦ 1) z) :=
    OCS.integrable_multUIntegrand (a := 1) (b := 1)
      ⟨measurable_const, one_pos, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩ z
  have h2 := integrable_log_mul_sub_one z
  have h3 := integrable_logKappa.const_mul z.re
  rw [OCS.multU_eq]
  simp_rw [hpt]
  have h23 : Integrable (fun t : ℝ ↦ Real.log ‖1 - z / t‖ * (logDensity t - 1) +
      z.re * ((1 - (Icc (-1 : ℝ) 1).indicator 1 t) * ((logDensity t - 1) / t))) := h2.add h3
  rw [integral_add h1 h23, integral_add h2 h3, integral_const_mul, multU_model hz,
    logKappa]
  ring

/-- The kernel `K_z(t) = (t - x)/((t - x)² + y²) - 1/t = Re(z / (t (t - z)))`. -/
def logKernel (z : ℂ) (t : ℝ) : ℝ := (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) - 1 / t

theorem abs_logKernel_le {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : t ≠ 0) :
    |logKernel z t| ≤ ‖z‖ / (|t| * ‖(t : ℂ) - z‖) := by
  have htz : (t : ℂ) - z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this; linarith
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have e1 : (1 / ((t : ℂ) - z)).re = (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring_nf
  have e2 : (1 / (t : ℂ)).re = 1 / t := by
    simp
  have e3 : logKernel z t = (z / ((t : ℂ) * ((t : ℂ) - z))).re := by
    have : z / ((t : ℂ) * ((t : ℂ) - z)) = 1 / ((t : ℂ) - z) - 1 / (t : ℂ) := by
      field_simp; ring
    rw [this, Complex.sub_re, e1, e2]; rfl
  rw [e3]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The breakpoints of the step density `m`. -/
def logBreak : Set ℝ := Set.range logPt ∪ Set.range logBary

theorem countable_logBreak : logBreak.Countable :=
  (Set.countable_range _).union (Set.countable_range _)

theorem continuousAt_logDensity {t : ℝ} (ht : t ∉ logBreak) : ContinuousAt logDensity t := by
  obtain ⟨h1, h2⟩ := logIdx_spec t
  set j := logIdx t
  have hne1 : t ≠ logPt j := fun h ↦ ht (Or.inl ⟨j, h.symm⟩)
  have hne2 : t ≠ logBary j := fun h ↦ ht (Or.inr ⟨j, h.symm⟩)
  have hp1 : logPt j < t := lt_of_le_of_ne h1 (Ne.symm hne1)
  rcases lt_or_gt_of_ne hne2 with h | h
  · have : logDensity =ᶠ[𝓝 t] fun _ ↦ logWeightL j := by
      filter_upwards [Ioo_mem_nhds hp1 h] with x hx
      exact logDensity_of_Ico_left hx.1.le hx.2
    exact continuousAt_const.congr this.symm
  · have : logDensity =ᶠ[𝓝 t] fun _ ↦ logWeightR j := by
      filter_upwards [Ioo_mem_nhds h h2] with x hx
      exact logDensity_of_Ico_right hx.1.le hx.2
    exact continuousAt_const.congr this.symm

theorem hasDerivAt_logW {t : ℝ} (ht : t ∉ logBreak) : HasDerivAt logW (logDensity t - 1) t := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (isMultWeight_logDensity.intervalIntegrable 0 t)
    measurable_logDensity.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_logDensity ht)
  exact h.sub (hasDerivAt_id' t)


theorem log_norm_one_sub_div_eq {z : ℂ} (hy : 0 < z.im) {t : ℝ} (ht : t ≠ 0) :
    Real.log ‖1 - z / t‖ = LogEx.phiK z t := by
  have hz1 : (t : ℂ) ≠ z := fun h ↦ by
    have := congrArg Complex.im h
    simp at this; linarith
  rw [OCS.log_norm_one_sub_div z ht hz1]
  have h := OCS.norm_ofReal_sub_sq z t
  rw [norm_sub_rev] at h
  have h1 : Real.log ‖(t : ℂ) - z‖ = Real.log ((t - z.re) ^ 2 + z.im ^ 2) / 2 := by
    rw [← h, Real.log_pow]; push_cast; ring
  unfold LogEx.phiK
  rw [h1, sub_zero, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

theorem hasDerivAt_log_norm_one_sub_div {z : ℂ} (hy : 0 < z.im) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log ‖1 - z / s‖) (LogEx.kern z t) t := by
  refine (LogEx.hasDerivAt_phi hy ht).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs
  exact log_norm_one_sub_div_eq hy hs

theorem abs_logW_le_sqrt : ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, |logW t| ≤ c * |t| ∧
    |logW t| ≤ c * (1 + |t|) ^ (1 / 2 : ℝ) := by
  obtain ⟨Cρ, hρ⟩ := abs_logW_add_posLog_le
  have hC0 : 0 ≤ Cρ := by
    have h := hρ 1
    simp only [abs_one] at h
    have hm : 0 < min (1 : ℝ) (1 / Real.sqrt (1 + 1)) := lt_min one_pos (by positivity)
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hm
    linarith [abs_nonneg (logW 1 + Real.posLog 1)]
  refine ⟨19 + Cρ + 2, by positivity, fun t ↦ ⟨?_, ?_⟩⟩
  · have := abs_logW_le t
    nlinarith [abs_nonneg t]
  · have h1 := hρ t
    have h2 : min |t| (1 / Real.sqrt (1 + |t|)) ≤ 1 := by
      refine (min_le_right _ _).trans ?_
      rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
      exact Real.one_le_sqrt.2 (by linarith [abs_nonneg t])
    have h3 : Real.posLog |t| ≤ 2 * Real.sqrt (1 + |t|) := by
      have h1 := Real.posLog_le_log_one_add (abs_nonneg t)
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show 0 < 1 + |t| by positivity))
      have h' : Real.log (Real.sqrt (1 + |t|)) = Real.log (1 + |t|) / 2 :=
        Real.log_sqrt (by positivity)
      linarith [Real.sqrt_nonneg (1 + |t|)]
    have h4 : 1 ≤ Real.sqrt (1 + |t|) := Real.one_le_sqrt.2 (by linarith [abs_nonneg t])
    rw [← Real.sqrt_eq_rpow]
    have h5 : |logW t| ≤ abs (logW t + Real.posLog |t|) + Real.posLog |t| := by
      have := abs_sub (logW t + Real.posLog |t|) (Real.posLog |t|)
      rw [add_sub_cancel_right, abs_of_nonneg (Real.posLog_nonneg (x := |t|))] at this
      exact this
    nlinarith [mul_le_mul_of_nonneg_left h2 hC0]

theorem integrable_kern_mul_logW {z : ℂ} (hy : 0 < z.im) :
    Integrable (fun t : ℝ ↦ logW t * LogEx.kern z t) := by
  obtain ⟨c, hc, hb⟩ := abs_logW_le_sqrt
  exact LogEx.integrable_mul_kern hy logW_lipschitz.continuous.aestronglyMeasurable hc
    (fun t ↦ (hb t).1) (fun t ↦ (hb t).2)

theorem continuous_Psi {z : ℂ} (hy : 0 < z.im) :
    Continuous (fun t : ℝ ↦ Real.log ‖1 - z / t‖ * logW t) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    -- continuity at `0`
    set g : ℝ → ℝ := fun s ↦ s * Real.log ((s - z.re) ^ 2 + z.im ^ 2) / 2 - s * Real.log s with hg
    have hgc : Continuous g := by
      have h1 : Continuous fun s : ℝ ↦ s * Real.log ((s - z.re) ^ 2 + z.im ^ 2) :=
        continuous_id.mul (Continuous.log (by fun_prop) (fun s ↦ by positivity))
      exact (h1.div_const 2).sub Real.continuous_mul_log
    have hg0 : g 0 = 0 := by simp [hg]
    have hbound : ∀ s : ℝ, ‖Real.log ‖1 - z / s‖ * logW s‖ ≤ 19 * ‖g s‖ := by
      intro s
      by_cases hs : s = 0
      · subst hs; simp [logW, OCS.multPrim_zero]
      · have h1 : s * Real.log ‖1 - z / s‖ = g s := by
          rw [log_norm_one_sub_div_eq hy hs]; simp only [hg, LogEx.phiK]; ring
        rw [Real.norm_eq_abs, abs_mul]
        have h2 := abs_logW_le s
        have h3 : |Real.log ‖1 - z / s‖| * |s| = ‖g s‖ := by
          rw [← h1, Real.norm_eq_abs, abs_mul, mul_comm]
        calc |Real.log ‖1 - z / s‖| * |logW s| ≤ |Real.log ‖1 - z / s‖| * (19 * |s|) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = 19 * (|Real.log ‖1 - z / s‖| * |s|) := by ring
          _ = 19 * ‖g s‖ := by rw [h3]
    have hlim : Tendsto (fun s : ℝ ↦ Real.log ‖1 - z / s‖ * logW s) (𝓝 0) (𝓝 0) := by
      refine squeeze_zero_norm hbound ?_
      have := (hgc.norm.tendsto 0).const_mul 19
      simpa [hg0] using this
    have h0 : Real.log ‖1 - z / ((0 : ℝ) : ℂ)‖ * logW 0 = 0 := by simp [logW, OCS.multPrim_zero]
    change Tendsto _ _ (𝓝 (Real.log ‖1 - z / ((0 : ℝ) : ℂ)‖ * logW 0))
    rw [h0]; exact hlim
  · exact ((hasDerivAt_log_norm_one_sub_div hy ht).continuousAt).mul
      logW_lipschitz.continuous.continuousAt

/-- The integrand of the integration by parts. -/
noncomputable def ibpDeriv (z : ℂ) (t : ℝ) : ℝ :=
  LogEx.kern z t * logW t + Real.log ‖1 - z / t‖ * (logDensity t - 1)

theorem integrable_ibpDeriv {z : ℂ} (hy : 0 < z.im) : Integrable (ibpDeriv z) := by
  have h1 := integrable_kern_mul_logW hy
  have h2 := integrable_log_mul_sub_one z
  have h3 : Integrable (fun t : ℝ ↦ LogEx.kern z t * logW t) :=
    h1.congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
  exact h3.add h2

theorem ftc_Psi {z : ℂ} (hy : 0 < z.im) {R : ℝ} (hR : 0 < R) :
    ∫ t in (-R)..R, ibpDeriv z t =
      Real.log ‖1 - z / R‖ * logW R - Real.log ‖1 - z / ((-R : ℝ) : ℂ)‖ * logW (-R) := by
  have hcount : (logBreak ∪ {0}).Countable := countable_logBreak.union (Set.countable_singleton 0)
  have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t : ℝ ↦ Real.log ‖1 - z / t‖ * logW t) (ibpDeriv z) (by linarith : -R ≤ R) hcount
    (continuous_Psi hy).continuousOn (fun t ht ↦ ?_)
    ((integrable_ibpDeriv hy).intervalIntegrable)
  · exact this
  · have ht0 : t ≠ 0 := fun h ↦ ht.2 (Or.inr h)
    have htB : t ∉ logBreak := fun h ↦ ht.2 (Or.inl h)
    exact (hasDerivAt_log_norm_one_sub_div hy ht0).mul (hasDerivAt_logW htB)

theorem tendsto_abs_log_quad_mul (b c C0 : ℝ) :
    Tendsto (fun R : ℝ ↦ |Real.log (1 + b * R⁻¹ + c * R⁻¹ ^ 2)| * (Real.log R + C0)) atTop
      (𝓝 0) := by
  have h1 := (LogEx.tendsto_slope_log_quad b c).abs
  have h2 : Tendsto (fun R : ℝ ↦ Real.log R / R) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h3 : Tendsto (fun R : ℝ ↦ C0 * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C0
  have h4 := h1.mul (h2.add h3)
  rw [add_zero, mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [abs_mul, abs_of_pos hR]
  field_simp

theorem tendsto_Psi {z : ℂ} (hy : 0 < z.im) :
    Tendsto (fun R : ℝ ↦ Real.log ‖1 - z / R‖ * logW R) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ Real.log ‖1 - z / ((-R : ℝ) : ℂ)‖ * logW (-R)) atTop (𝓝 0) := by
  obtain ⟨Cρ, hρ⟩ := abs_logW_add_posLog_le
  set c : ℝ := z.re ^ 2 + z.im ^ 2
  -- bound on `W` at `±R`
  have hW : ∀ R : ℝ, 1 ≤ R → |logW R| ≤ Real.log R + |Cρ| ∧ |logW (-R)| ≤ Real.log R + |Cρ| := by
    intro R hR
    have hb : ∀ t : ℝ, |t| = R → |logW t| ≤ Real.log R + |Cρ| := by
      intro t ht
      have h1 := hρ t
      have h2 : min |t| (1 / Real.sqrt (1 + |t|)) ≤ 1 := by
        refine (min_le_right _ _).trans ?_
        rw [div_le_one (Real.sqrt_pos.2 (by positivity))]
        exact Real.one_le_sqrt.2 (by linarith [abs_nonneg t])
      have h3 : Cρ * min |t| (1 / Real.sqrt (1 + |t|)) ≤ |Cρ| := by
        calc _ ≤ |Cρ| * min |t| (1 / Real.sqrt (1 + |t|)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (le_min (abs_nonneg t) (by positivity))
          _ ≤ |Cρ| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |Cρ| := mul_one _
      have h4 : Real.posLog |t| = Real.log R := by
        rw [Real.posLog_abs, Real.posLog_eq_log (by rw [ht]; exact hR), ← Real.log_abs, ht]
      have h5 : |logW t| ≤ abs (logW t + Real.posLog |t|) + Real.posLog |t| := by
        have := abs_sub (logW t + Real.posLog |t|) (Real.posLog |t|)
        rw [add_sub_cancel_right, abs_of_nonneg (Real.posLog_nonneg (x := |t|))] at this
        exact this
      linarith
    exact ⟨hb R (abs_of_pos (by linarith)), hb (-R) (by rw [abs_neg, abs_of_pos (by linarith)])⟩
  have hlim := (tendsto_abs_log_quad_mul (-2 * z.re) c |Cρ|).div_const 2
  have hlim2 := (tendsto_abs_log_quad_mul (-2 * -z.re) c |Cρ|).div_const 2
  rw [zero_div] at hlim hlim2
  constructor
  · refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hRpos : 0 < R := by linarith
    have hφ : Real.log ‖1 - z / R‖ =
        Real.log (1 + (-2 * z.re) * R⁻¹ + c * R⁻¹ ^ 2) / 2 := by
      rw [log_norm_one_sub_div_eq hy hRpos.ne']
      unfold LogEx.phiK
      rw [LogEx.log_sq_add_sq_eq (x := z.re) (y := z.im) hRpos hy z.re (Or.inl rfl)]
      ring
    rw [Real.norm_eq_abs, abs_mul, hφ, abs_div, abs_two]
    calc |Real.log (1 + (-2 * z.re) * R⁻¹ + c * R⁻¹ ^ 2)| / 2 * |logW R|
        ≤ |Real.log (1 + (-2 * z.re) * R⁻¹ + c * R⁻¹ ^ 2)| / 2 * (Real.log R + |Cρ|) :=
          mul_le_mul_of_nonneg_left (hW R hR).1 (by positivity)
      _ = |Real.log (1 + (-2 * z.re) * R⁻¹ + c * R⁻¹ ^ 2)| * (Real.log R + |Cρ|) / 2 := by ring
  · refine squeeze_zero_norm' ?_ hlim2
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hRpos : 0 < R := by linarith
    have hφ : Real.log ‖1 - z / ((-R : ℝ) : ℂ)‖ =
        Real.log (1 + (-2 * -z.re) * R⁻¹ + c * R⁻¹ ^ 2) / 2 := by
      rw [log_norm_one_sub_div_eq hy (neg_ne_zero.2 hRpos.ne')]
      unfold LogEx.phiK
      have e : (-R - z.re) ^ 2 = (R - -z.re) ^ 2 := by ring
      rw [e, LogEx.log_sq_add_sq_eq (x := z.re) (y := z.im) hRpos hy (-z.re) (Or.inr rfl),
        Real.log_neg_eq_log]
      ring
    rw [Real.norm_eq_abs, abs_mul, hφ, abs_div, abs_two]
    calc |Real.log (1 + (-2 * -z.re) * R⁻¹ + c * R⁻¹ ^ 2)| / 2 * |logW (-R)|
        ≤ |Real.log (1 + (-2 * -z.re) * R⁻¹ + c * R⁻¹ ^ 2)| / 2 * (Real.log R + |Cρ|) :=
          mul_le_mul_of_nonneg_left (hW R hR).2 (by positivity)
      _ = |Real.log (1 + (-2 * -z.re) * R⁻¹ + c * R⁻¹ ^ 2)| * (Real.log R + |Cρ|) / 2 := by ring

theorem integral_ibpDeriv_eq_zero {z : ℂ} (hy : 0 < z.im) : ∫ t : ℝ, ibpDeriv z t = 0 := by
  have hf := integrable_ibpDeriv hy
  have hlim := intervalIntegral_tendsto_integral hf (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id
  obtain ⟨h1, h2⟩ := tendsto_Psi hy
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, ibpDeriv z t) atTop (𝓝 0) := by
    have := h1.sub h2
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact (ftc_Psi hy hR).symm
  exact tendsto_nhds_unique hlim hlim2

theorem integral_log_mul_sub_one_eq' {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, Real.log ‖1 - z / t‖ * (logDensity t - 1) = -∫ t : ℝ, logW t * LogEx.kern z t := by
  have h1 := integrable_log_mul_sub_one z
  have h2 : Integrable (fun t : ℝ ↦ LogEx.kern z t * logW t) :=
    (integrable_kern_mul_logW hz).congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
  have h0 := integral_ibpDeriv_eq_zero hz
  unfold ibpDeriv at h0
  rw [integral_add h2 h1] at h0
  have e : ∫ t : ℝ, logW t * LogEx.kern z t = ∫ t : ℝ, LogEx.kern z t * logW t :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
  rw [e]
  linarith

/-- Integration by parts: `V(z) = -∫ W(t) K_z(t) dt`. -/
theorem integral_log_mul_sub_one_eq {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, Real.log ‖1 - z / t‖ * (logDensity t - 1) = -∫ t : ℝ, logW t * logKernel z t := by
  exact integral_log_mul_sub_one_eq' hz

/-- `∫_0^∞ log((1+σ)/|1-σ|) dσ/σ < ∞` (its value is `π²/2`). -/
theorem integrableOn_log_ratio_div :
    IntegrableOn (fun σ : ℝ ↦ Real.log ((1 + σ) / |1 - σ|) / σ) (Ioi 0) := by
  have hmeas : Measurable (fun σ : ℝ ↦ Real.log ((1 + σ) / |1 - σ|) / σ) := by fun_prop
  have hnn : ∀ σ : ℝ, 0 < σ → 1 ≤ (1 + σ) / |1 - σ| ∨ |1 - σ| = 0 := by
    intro σ hσ
    by_cases h : |1 - σ| = 0
    · exact Or.inr h
    · left
      have hp : 0 < |1 - σ| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)
      rw [one_le_div hp]
      rcases abs_cases (1 - σ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hf0 : ∀ σ : ℝ, 0 < σ → 0 ≤ Real.log ((1 + σ) / |1 - σ|) := by
    intro σ hσ
    rcases hnn σ hσ with h | h
    · exact Real.log_nonneg h
    · rw [h]; simp
  -- region (0, 2]
  have hI : IntervalIntegrable (fun σ : ℝ ↦ 4 + 2 * Real.log 3 + 2 * |Real.log (1 - σ)|)
      volume 0 2 := by
    have h1 : IntervalIntegrable (fun σ : ℝ ↦ Real.log (1 - σ)) volume 0 2 := by
      have := (intervalIntegral.intervalIntegrable_log' (a := (-1 : ℝ)) (b := 1)).comp_sub_left 1
      have h2 := this.symm
      norm_num at h2
      exact h2
    exact (intervalIntegrable_const.add (h1.abs.const_mul 2))
  have hI' : IntegrableOn (fun σ : ℝ ↦ 4 + 2 * Real.log 3 + 2 * |Real.log (1 - σ)|) (Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 hI
  have hA : IntegrableOn (fun σ : ℝ ↦ Real.log ((1 + σ) / |1 - σ|) / σ) (Ioc 0 2) := by
    refine Integrable.mono' hI' hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun σ hσ ↦ ?_
    obtain ⟨hσ0, hσ2⟩ := hσ
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf0 σ hσ0) hσ0.le)]
    by_cases h1 : σ = 1
    · subst h1
      simp only [sub_self, abs_zero, div_zero, Real.log_zero, div_one, mul_zero, add_zero,
        ge_iff_le]
      positivity
    have hp : 0 < |1 - σ| := abs_pos.2 (sub_ne_zero.2 (Ne.symm h1))
    have hlog : Real.log ((1 + σ) / |1 - σ|) = Real.log (1 + σ) - Real.log |1 - σ| :=
      Real.log_div (by linarith) hp.ne'
    have hA0 := hf0 σ hσ0
    have hRHS : 4 ≤ 4 + 2 * Real.log 3 + 2 * |Real.log (1 - σ)| := by
      have := abs_nonneg (Real.log (1 - σ)); linarith
    rcases le_or_gt σ (1 / 2) with hs | hs
    · have h1s : |1 - σ| = 1 - σ := abs_of_nonneg (by linarith)
      have hx := Real.log_le_sub_one_of_pos (show 0 < (1 + σ) / |1 - σ| by positivity)
      have : (1 + σ) / |1 - σ| - 1 ≤ 4 * σ := by
        rw [h1s, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
        nlinarith
      rw [div_le_iff₀ hσ0]
      nlinarith
    · have hl1 : Real.log (1 + σ) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
      have hl2 : -Real.log |1 - σ| ≤ |Real.log (1 - σ)| := by
        rw [← Real.log_abs (1 - σ)]; exact neg_le_abs _
      rw [div_le_iff₀ hσ0]
      nlinarith [abs_nonneg (Real.log (1 - σ))]
  -- region `(2, ∞)`
  have hB : IntegrableOn (fun σ : ℝ ↦ Real.log ((1 + σ) / |1 - σ|) / σ) (Ioi 2) := by
    have hg : IntegrableOn (fun σ : ℝ ↦ 4 * σ ^ (-2 : ℝ)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 4
    refine Integrable.mono' hg hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun σ hσ ↦ ?_
    have hσ2 : 2 < σ := hσ
    have hσ0 : 0 < σ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hf0 σ hσ0) hσ0.le)]
    have h1s : |1 - σ| = σ - 1 := by rw [abs_of_nonpos (by linarith)]; ring
    have hx := Real.log_le_sub_one_of_pos (show 0 < (1 + σ) / |1 - σ| by
      rw [h1s]; apply div_pos <;> linarith)
    have : (1 + σ) / |1 - σ| - 1 ≤ 4 / σ := by
      rw [h1s, div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hσ0]
      nlinarith
    rw [Real.rpow_neg hσ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_le_iff₀ hσ0]
    have h4 : Real.log ((1 + σ) / |1 - σ|) ≤ 4 / σ := hx.trans this
    refine h4.trans (le_of_eq ?_)
    field_simp
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num)]
  exact hA.union hB

/-- The Hilbert-transform estimate for `log⁺|t|`: `|∫ log⁺|t| K_z(t) dt| ≤ C` for `Im z ≥ 1`. -/
theorem abs_integral_posLog_mul_logKernel_le : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    Integrable (fun t : ℝ ↦ Real.posLog |t| * logKernel z t) ∧
      |∫ t : ℝ, Real.posLog |t| * logKernel z t| ≤ C := by
  have hH : IntegrableOn LogEx.Hrat (Ioi 0) := integrableOn_log_ratio_div
  refine ⟨∫ s in Ioi (0 : ℝ), LogEx.Hrat s, fun z hz ↦ ?_⟩
  have hy : 0 < z.im := by linarith
  exact ⟨LogEx.integrable_posLog_kern hy, LogEx.abs_integral_posLog_kern_le hy hH⟩

/-- Pointwise bound used in `integral_abs_rho_logKernel_le`: if `|r| ≤ C |t|` and
`|r| ≤ C (1 + |t|)^(-1/2)` then `|r| / |t| ≤ 3 C (1 + |t|)^(-3/2)`. -/
private theorem abs_mul_inv_le {Cρ r t : ℝ} (hC0 : 0 ≤ Cρ) (hρ1 : |r| ≤ Cρ * |t|)
    (hρ2 : |r| ≤ Cρ * (1 + |t|) ^ (-(1 / 2 : ℝ))) :
    |r| * |t⁻¹| ≤ Cρ * (3 * (1 + |t|) ^ (-(3 / 2 : ℝ))) := by
  have hw12 : ∀ t : ℝ, (1 + |t|) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + |t|) := fun t ↦ by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have hw32 : ∀ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ)) = 1 / Real.sqrt (1 + |t|) ^ 3 := fun t ↦ by
    have h1 : (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
    rw [Real.rpow_neg (by positivity), h1, Real.rpow_mul (by positivity), Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, one_div]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [inv_zero, abs_zero, mul_zero, add_zero, Real.one_rpow, mul_one, Nat.ofNat_pos,
      mul_nonneg_iff_of_pos_right]
    positivity
  have htp : 0 < |t| := abs_pos.2 ht0
  set s : ℝ := Real.sqrt (1 + |t|) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 1 + |t| := Real.sq_sqrt (by positivity)
  rw [hw32, ← hs, abs_inv]
  rcases le_or_gt 1 |t| with h1 | h1
  · have := hρ2
    rw [hw12, ← hs] at this
    calc |r| * |t|⁻¹ ≤ Cρ * (1 / s) * |t|⁻¹ :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ Cρ * (3 * (1 / s ^ 3)) := by
          have : |t|⁻¹ ≤ 2 / s ^ 2 := by
            rw [inv_eq_one_div, div_le_div_iff₀ htp (by positivity)]
            nlinarith
          calc Cρ * (1 / s) * |t|⁻¹ ≤ Cρ * (1 / s) * (2 / s ^ 2) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = Cρ * (2 * (1 / s ^ 3)) := by field_simp
            _ ≤ _ := by
                have : 0 ≤ Cρ * (1 / s ^ 3) := by positivity
                nlinarith
  · have := hρ1
    calc |r| * |t|⁻¹ ≤ Cρ * |t| * |t|⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
      _ = Cρ := by field_simp
      _ ≤ Cρ * (3 * (1 / s ^ 3)) := by
          have hs1 : s < 3 / 2 := by nlinarith
          have hs3 : s ^ 3 ≤ 3 := by nlinarith [sq_nonneg s]
          have : 1 ≤ 3 * (1 / s ^ 3) := by
            rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]; linarith
          nlinarith

/-- `∫ |ρ| |K_z| ≤ C` for `Im z ≥ 1`, for `ρ` as in `abs_logW_add_posLog_le`. -/
theorem integral_abs_rho_logKernel_le : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    Integrable (fun t : ℝ ↦ |logW t + Real.posLog (|t|)| * |logKernel z t|) ∧
      ∫ t : ℝ, |logW t + Real.posLog (|t|)| * |logKernel z t| ≤ C := by
  obtain ⟨Cρ, hρ⟩ := abs_logW_add_posLog_le
  have hC0 : 0 ≤ Cρ := by
    have h := hρ 1
    simp only [abs_one] at h
    have hm : 0 < min (1 : ℝ) (1 / Real.sqrt (1 + 1)) := lt_min one_pos (by positivity)
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hm
    linarith [abs_nonneg (logW 1 + Real.posLog 1)]
  set I₁ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  set I₂ : ℝ := ∫ s : ℝ, (1 + s ^ 2) ^ (-(3 / 4 : ℝ))
  refine ⟨Cρ * (3 * I₁ + (I₁ / 3 + 2 / 3 * I₂)), fun z hz ↦ ?_⟩
  have hy : 0 < z.im := by linarith
  set ρ : ℝ → ℝ := fun t ↦ logW t + Real.posLog |t|
  have hρc : Continuous ρ :=
    logW_lipschitz.continuous.add (Real.continuous_posLog.comp continuous_abs)
  have hρ1 : ∀ t, |ρ t| ≤ Cρ * |t| := fun t ↦
    (hρ t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0)
  have hρ2 : ∀ t, |ρ t| ≤ Cρ * (1 + |t|) ^ (-(1 / 2 : ℝ)) := fun t ↦ by
    refine (hρ t).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_of_eq ?_)) hC0)
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have hρ3 : ∀ t, |ρ t| ≤ Cρ * (1 + |t|) ^ (1 / 2 : ℝ) := fun t ↦ by
    refine (hρ2 t).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    calc (1 + |t|) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)
      _ ≤ (1 + |t|) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hint : Integrable (fun t : ℝ ↦ ρ t * LogEx.kern z t) :=
    LogEx.integrable_mul_kern hy hρc.aestronglyMeasurable hC0 hρ1 hρ3
  have hint' : Integrable (fun t : ℝ ↦ |logW t + Real.posLog (|t|)| * |logKernel z t|) := by
    have := hint.norm
    refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    rfl
  refine ⟨hint', ?_⟩
  -- the majorant
  set g : ℝ → ℝ := fun t ↦ Cρ * (3 * (1 + |t|) ^ (-(3 / 2 : ℝ)) +
    (1 + |t|) ^ (-(1 / 2 : ℝ)) * (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ))) with hg
  have hgint : Integrable g :=
    ((LogEx.integrable_rpow_three_half.const_mul 3).add (LogEx.integrable_uv z.re)).const_mul Cρ
  have hpt : ∀ t : ℝ, |logW t + Real.posLog (|t|)| * |logKernel z t| ≤ g t := by
    intro t
    have hK : |logKernel z t| ≤ (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ)) + |t⁻¹| :=
      LogEx.abs_kern_le_uv hz t
    have hv0 : 0 ≤ (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
    have hr0 : 0 ≤ |ρ t| := abs_nonneg _
    have hA : |ρ t| * (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ)) ≤
        Cρ * ((1 + |t|) ^ (-(1 / 2 : ℝ)) * (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ))) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hρ2 t) hv0
    have hB : |ρ t| * |t⁻¹| ≤ Cρ * (3 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
      abs_mul_inv_le hC0 (hρ1 t) (hρ2 t)
    calc |logW t + Real.posLog (|t|)| * |logKernel z t|
        = |ρ t| * |logKernel z t| := rfl
      _ ≤ |ρ t| * ((1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ)) + |t⁻¹|) :=
          mul_le_mul_of_nonneg_left hK hr0
      _ = |ρ t| * (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ)) + |ρ t| * |t⁻¹| := by ring
      _ ≤ g t := by rw [hg]; simp only []; nlinarith
  calc ∫ t : ℝ, |logW t + Real.posLog (|t|)| * |logKernel z t| ≤ ∫ t, g t :=
        integral_mono hint' hgint hpt
    _ = Cρ * (3 * I₁ + ∫ t : ℝ,
          (1 + |t|) ^ (-(1 / 2 : ℝ)) * (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ))) := by
        rw [hg, integral_const_mul, integral_add ((LogEx.integrable_rpow_three_half).const_mul 3)
          (LogEx.integrable_uv z.re), integral_const_mul]
    _ ≤ _ := by
        have := LogEx.integral_uv_le z.re
        have h2 : Cρ * (3 * I₁ + ∫ t : ℝ,
            (1 + |t|) ^ (-(1 / 2 : ℝ)) * (1 + (t - z.re) ^ 2) ^ (-(1 / 2 : ℝ))) ≤
            Cρ * (3 * I₁ + (I₁ / 3 + 2 / 3 * I₂)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
        exact h2

theorem abs_integral_log_mul_sub_one_le : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    |∫ t : ℝ, Real.log ‖1 - z / t‖ * (logDensity t - 1)| ≤ C := by
  obtain ⟨C1, hC1⟩ := abs_integral_posLog_mul_logKernel_le
  obtain ⟨C2, hC2⟩ := integral_abs_rho_logKernel_le
  refine ⟨C1 + C2, fun z hz ↦ ?_⟩
  have hz0 : 0 < z.im := by linarith
  obtain ⟨hI1, hb1⟩ := hC1 z hz
  obtain ⟨hI2, hb2⟩ := hC2 z hz
  rw [integral_log_mul_sub_one_eq hz0]
  -- measurability of ρ K
  have hWc : Continuous logW := logW_lipschitz.continuous
  have hρc : Continuous (fun t : ℝ ↦ logW t + Real.posLog (|t|)) :=
    hWc.add (Real.continuous_posLog.comp continuous_abs)
  have hKm : Measurable (logKernel z) := by
    unfold logKernel
    have h1 : Measurable (fun t : ℝ ↦ (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2)) := by fun_prop
    have h2 : Measurable (fun t : ℝ ↦ 1 / t) := by fun_prop
    exact h1.sub h2
  have hI3 : Integrable (fun t : ℝ ↦ (logW t + Real.posLog (|t|)) * logKernel z t) := by
    refine Integrable.mono' hI2 (hρc.measurable.mul hKm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
  have e : ∀ t : ℝ, logW t * logKernel z t =
      (logW t + Real.posLog (|t|)) * logKernel z t - Real.posLog (|t|) * logKernel z t :=
    fun t ↦ by ring
  simp_rw [e]
  rw [integral_sub hI3 hI1]
  have h3 : |∫ t : ℝ, (logW t + Real.posLog (|t|)) * logKernel z t| ≤ C2 := by
    refine (abs_integral_le_integral_abs).trans ?_
    refine le_trans (integral_mono hI3.abs hI2 (fun t ↦ ?_)) hb2
    simp only [abs_mul, le_refl]
  have h4 := abs_le.1 hb1
  have h5 := abs_le.1 h3
  rw [neg_sub, abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- Comparison in the strip: `|U(x + iy) - U(x + i)| ≤ 20 π` for `0 ≤ y ≤ 1`. -/
theorem abs_multU_sub_multU_le {z : ℂ} (h0 : 0 ≤ z.im) (h1 : z.im ≤ 1) :
    |OCS.multU logDensity 0 z - OCS.multU logDensity 0 ((z.re : ℂ) + Complex.I)| ≤
      20 * Real.pi := by
  set z' : ℂ := (z.re : ℂ) + Complex.I with hz'
  have hre : z'.re = z.re := by simp [hz']
  have him : z'.im = 1 := by simp [hz']
  have hw : OCS.IsMultWeight logDensity (1 / 10) 20 := isMultWeight_logDensity
  have i1 := OCS.integrable_multUIntegrand hw z
  have i2 := OCS.integrable_multUIntegrand hw z'
  have hg : Integrable (fun t : ℝ ↦ 10 * Real.log (1 + 1 / (t - z.re) ^ 2)) :=
    (LogEx.integrable_log_one_add_inv_sq.comp_sub_right z.re).const_mul 10
  have hdiff : OCS.multU logDensity 0 z - OCS.multU logDensity 0 z' =
      ∫ t : ℝ, (OCS.multUIntegrand logDensity z t - OCS.multUIntegrand logDensity z' t) := by
    rw [OCS.multU_eq, OCS.multU_eq, integral_sub i1 i2]; ring
  have hbound : ∀ᵐ t : ℝ, ‖OCS.multUIntegrand logDensity z t - OCS.multUIntegrand logDensity z' t‖ ≤
      10 * Real.log (1 + 1 / (t - z.re) ^ 2) := by
    filter_upwards [OCS.ae_ne_real 0, OCS.ae_ne_real z.re] with t ht0 htx
    have hs : 0 < (t - z.re) ^ 2 := by
      have : t - z.re ≠ 0 := sub_ne_zero.2 htx
      positivity
    have hz1 : (t : ℂ) ≠ z := fun h ↦ htx (by simpa using congrArg Complex.re h)
    have hz2 : (t : ℂ) ≠ z' := fun h ↦ htx (by simpa [hz'] using congrArg Complex.re h)
    have hn1 : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
      rw [norm_sub_rev]; exact OCS.norm_ofReal_sub_sq z t
    have hn2 : ‖(t : ℂ) - z'‖ ^ 2 = (t - z.re) ^ 2 + 1 := by
      rw [norm_sub_rev, OCS.norm_ofReal_sub_sq z' t, hre, him]; ring
    have hL1 : Real.log ‖(t : ℂ) - z‖ = Real.log ((t - z.re) ^ 2 + z.im ^ 2) / 2 := by
      rw [← hn1, Real.log_pow]; push_cast; ring
    have hL2 : Real.log ‖(t : ℂ) - z'‖ = Real.log ((t - z.re) ^ 2 + 1) / 2 := by
      rw [← hn2, Real.log_pow]; push_cast; ring
    have hre' : (z / (t : ℂ)).re = (z' / (t : ℂ)).re := by
      rw [Complex.div_ofReal_re, Complex.div_ofReal_re, hre]
    have hdi : OCS.multUIntegrand logDensity z t - OCS.multUIntegrand logDensity z' t =
        (Real.log ‖(t : ℂ) - z‖ - Real.log ‖(t : ℂ) - z'‖) * logDensity t := by
      unfold OCS.multUIntegrand
      rw [OCS.log_norm_one_sub_div z ht0 hz1, OCS.log_norm_one_sub_div z' ht0 hz2, hre']
      ring
    rw [hdi, hL1, hL2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ((logDensity_bounds t).1.trans' (by norm_num))]
    have hy2 : z.im ^ 2 ≤ 1 := by nlinarith
    have hy0 : 0 ≤ z.im ^ 2 := sq_nonneg _
    have hA : Real.log ((t - z.re) ^ 2 + z.im ^ 2) ≤ Real.log ((t - z.re) ^ 2 + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hB : Real.log ((t - z.re) ^ 2) ≤ Real.log ((t - z.re) ^ 2 + z.im ^ 2) :=
      Real.log_le_log hs (by linarith)
    have hC : Real.log (1 + 1 / (t - z.re) ^ 2) =
        Real.log ((t - z.re) ^ 2 + 1) - Real.log ((t - z.re) ^ 2) := by
      rw [← Real.log_div (by positivity) hs.ne']
      congr 1; field_simp
    have hm := (logDensity_bounds t).2
    have hm0 : 0 ≤ logDensity t := (logDensity_bounds t).1.trans' (by norm_num)
    have hd : |Real.log ((t - z.re) ^ 2 + z.im ^ 2) / 2 - Real.log ((t - z.re) ^ 2 + 1) / 2| ≤
        Real.log (1 + 1 / (t - z.re) ^ 2) / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hg0 : 0 ≤ Real.log (1 + 1 / (t - z.re) ^ 2) / 2 := by
      have : 0 ≤ 1 / (t - z.re) ^ 2 := by positivity
      have := Real.log_nonneg (show (1:ℝ) ≤ 1 + 1 / (t - z.re) ^ 2 by linarith)
      linarith
    calc _ ≤ (Real.log (1 + 1 / (t - z.re) ^ 2) / 2) * 20 := mul_le_mul hd hm hm0 hg0
      _ = _ := by ring
  calc |OCS.multU logDensity 0 z - OCS.multU logDensity 0 z'|
      = ‖∫ t : ℝ, (OCS.multUIntegrand logDensity z t - OCS.multUIntegrand logDensity z' t)‖ := by
        rw [hdiff, Real.norm_eq_abs]
    _ ≤ ∫ t : ℝ, 10 * Real.log (1 + 1 / (t - z.re) ^ 2) :=
        norm_integral_le_of_norm_le hg hbound
    _ = 20 * Real.pi := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun t ↦ Real.log (1 + 1 / t ^ 2)) z.re, LogEx.integral_log_one_add_inv_sq]; ring

/-- **The sine-type estimate**: `U(z) = π Im z + κ Re z + O(1)` for `Im z ≥ 0`. -/
theorem logDensity_U_estimate : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
    |OCS.multU logDensity 0 z - Real.pi * z.im - logKappa * z.re| ≤ C := by
  obtain ⟨C1, hC1⟩ := abs_integral_log_mul_sub_one_le
  refine ⟨20 * Real.pi + C1 + Real.pi, fun z hz ↦ ?_⟩
  have hπ := Real.pi_pos
  rcases le_or_gt 1 z.im with h1 | h1
  · rw [multU_logDensity_eq (by linarith)]
    have := hC1 z h1
    have e : Real.pi * z.im + logKappa * z.re +
        (∫ t : ℝ, Real.log ‖1 - z / t‖ * (logDensity t - 1)) - Real.pi * z.im - logKappa * z.re =
        ∫ t : ℝ, Real.log ‖1 - z / t‖ * (logDensity t - 1) := by ring
    rw [e]
    have : 0 ≤ 20 * Real.pi + Real.pi := by positivity
    linarith
  · set z' : ℂ := (z.re : ℂ) + Complex.I with hz'
    have hre : z'.re = z.re := by simp [hz']
    have him : z'.im = 1 := by simp [hz']
    have h2 := abs_multU_sub_multU_le hz h1.le
    have h3 := hC1 z' (by rw [him])
    have hU' := multU_logDensity_eq (z := z') (by rw [him]; norm_num)
    rw [hre, him] at hU'
    have h4 : |OCS.multU logDensity 0 z' - Real.pi - logKappa * z.re| ≤ C1 := by
      rw [hU']
      have e : Real.pi * 1 + logKappa * z.re +
          (∫ t : ℝ, Real.log ‖1 - z' / t‖ * (logDensity t - 1)) - Real.pi - logKappa * z.re =
          ∫ t : ℝ, Real.log ‖1 - z' / t‖ * (logDensity t - 1) := by ring
      rw [e]; exact h3
    have h5 := abs_le.1 h2
    have h6 := abs_le.1 h4
    rw [abs_le]
    constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2]

end FF
