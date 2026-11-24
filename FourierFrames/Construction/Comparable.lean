/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import OrtegaCerdaSeip.Lemma3.Main

/-!
# Comparability of `A = OCS.multF m 0` on all of `ℂ` (aux file for `Construction.lean`, M07 §2.1)
-/

open MeasureTheory Metric Set Complex Filter Topology

noncomputable section

namespace FF

namespace Comparable

variable {m : ℝ → ℝ} {a b : ℝ}

theorem abs_im_le_infDist (z : ℂ) :
    |z.im| ≤ infDist z (OCS.multGammaC m) := by
  have hmem : ((OCS.multBary m 0 : ℝ) : ℂ) ∈ OCS.multGammaC m := ⟨_, ⟨0, rfl⟩, rfl⟩
  have hne : (OCS.multGammaC m).Nonempty := ⟨_, hmem⟩
  rw [le_infDist hne]
  intro y hy
  have := OCS.im_eq_zero_of_mem_multGammaC hy
  rw [dist_eq_norm]
  calc |z.im| = |(z - y).im| := by simp [this]
    _ ≤ ‖z - y‖ := Complex.abs_im_le_norm _

theorem infDist_le_add (hw : OCS.IsMultWeight m a b) (z : ℂ) :
    infDist z (OCS.multGammaC m) ≤ |z.im| + 1 / a := by
  have ha := hw.pos
  set k := OCS.multIdx m z.re
  have h1 := OCS.multIdx_mem hw z.re
  have h2 := OCS.multBary_mem hw k
  have h3 := (OCS.multPt_succ_sub_bounds hw k).2
  have hmem : ((OCS.multBary m k : ℝ) : ℂ) ∈ OCS.multGammaC m := ⟨_, ⟨k, rfl⟩, rfl⟩
  refine (infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hapos : 0 < a / (2 * b ^ 2) := by have := hw.b_pos; positivity
  have : |z.re - OCS.multBary m k| ≤ 1 / a := by
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
  linarith [abs_sub_comm z.re (OCS.multBary m k)]

theorem norm_multF_far (hw : OCS.IsMultWeight m a b) {z : ℂ} (hz : 1 ≤ |z.im|) :
    Real.exp (-(Real.pi / (2 * a))) * Real.exp (OCS.multU m 0 z) ≤ ‖OCS.multF m 0 z‖ ∧
      ‖OCS.multF m 0 z‖ ≤ Real.exp (Real.pi / (2 * a)) * Real.exp (OCS.multU m 0 z) := by
  have hz0 : z.im ≠ 0 := by
    intro h; rw [h] at hz; simp at hz; linarith
  have ha := hw.pos
  have h3 := OCS.multF_estimate_three hw 0 hz0
  have hbd : Real.pi / (2 * a) / |z.im| ≤ Real.pi / (2 * a) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ Real.pi / (2 * a) := by positivity
    nlinarith
  have hre := Complex.abs_re_le_norm
    (OCS.multL m 0 z - OCS.multU m 0 z - Complex.I * OCS.multV m 0 z)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero] at hre
  have hn : ‖OCS.multF m 0 z‖ = Real.exp (OCS.multL m 0 z).re := by
    rw [← OCS.exp_multL hw 0 hz0, Complex.norm_exp]
  have hb : |(OCS.multL m 0 z).re - OCS.multU m 0 z| ≤ Real.pi / (2 * a) := by
    refine hre.trans (h3.trans hbd) |>.trans' ?_
    simp
  rw [abs_le] at hb
  rw [hn]
  constructor
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  · rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)

/-- `A` is comparable to `e^U min(1, dist(·, Γ))` on all of `ℂ`. -/
theorem norm_multF_comparable (hw : OCS.IsMultWeight m a b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ,
      c₁ * Real.exp (OCS.multU m 0 z) * min 1 (infDist z (OCS.multGammaC m)) ≤
        ‖OCS.multF m 0 z‖ ∧
      ‖OCS.multF m 0 z‖ ≤
        c₂ * Real.exp (OCS.multU m 0 z) * min 1 (infDist z (OCS.multGammaC m)) := by
  have ha := hw.pos
  obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := OCS.multF_estimate_two hw 0
  set D := 1 + 1 / a with hD
  have hD1 : 1 ≤ D := by have : 0 < 1 / a := by positivity
                         linarith
  refine ⟨min (Real.exp (-(Real.pi / (2 * a)))) d₁, max (Real.exp (Real.pi / (2 * a))) (d₂ * D),
    lt_min (Real.exp_pos _) hd₁, lt_max_of_lt_left (Real.exp_pos _), fun z ↦ ?_⟩
  have hU := Real.exp_pos (OCS.multU m 0 z)
  have hdn : 0 ≤ infDist z (OCS.multGammaC m) := infDist_nonneg
  by_cases hz : 1 ≤ |z.im|
  · have hmin : min 1 (infDist z (OCS.multGammaC m)) = 1 :=
      min_eq_left (hz.trans (abs_im_le_infDist z))
    obtain ⟨h1, h2⟩ := norm_multF_far hw hz
    rw [hmin, mul_one, mul_one]
    constructor
    · exact le_trans (by gcongr; exact min_le_left _ _) h1
    · exact le_trans h2 (by gcongr; exact le_max_left _ _)
  · push Not at hz
    obtain ⟨h1, h2⟩ := hd z hz.le
    have hexp : ‖OCS.multF m 0 z‖ * Real.exp (-OCS.multU m 0 z) =
        ‖OCS.multF m 0 z‖ / Real.exp (OCS.multU m 0 z) := by
      rw [Real.exp_neg, div_eq_mul_inv]
    rw [hexp, le_div_iff₀ hU] at h1
    rw [hexp, div_le_iff₀ hU] at h2
    have hdD : infDist z (OCS.multGammaC m) ≤ D := by
      refine (infDist_le_add hw z).trans ?_
      rw [hD]; linarith
    have hm1 : min 1 (infDist z (OCS.multGammaC m)) ≤ infDist z (OCS.multGammaC m) := min_le_right _ _
    have hm2 : infDist z (OCS.multGammaC m) ≤ D * min 1 (infDist z (OCS.multGammaC m)) := by
      rcases le_total (infDist z (OCS.multGammaC m)) 1 with h | h
      · rw [min_eq_right h]; nlinarith
      · rw [min_eq_left h]; linarith
    have hm0 : 0 ≤ min 1 (infDist z (OCS.multGammaC m)) := le_min zero_le_one hdn
    constructor
    · calc _ ≤ d₁ * Real.exp (OCS.multU m 0 z) * min 1 (infDist z (OCS.multGammaC m)) := by
            gcongr; exact min_le_right _ _
        _ ≤ d₁ * infDist z (OCS.multGammaC m) * Real.exp (OCS.multU m 0 z) := by
            nlinarith [mul_nonneg hU.le hm0, mul_pos hd₁ hU]
        _ ≤ _ := h1
    · calc ‖OCS.multF m 0 z‖ ≤ d₂ * infDist z (OCS.multGammaC m) * Real.exp (OCS.multU m 0 z) := h2
        _ ≤ d₂ * (D * min 1 (infDist z (OCS.multGammaC m))) * Real.exp (OCS.multU m 0 z) := by
            gcongr
        _ = (d₂ * D) * Real.exp (OCS.multU m 0 z) * min 1 (infDist z (OCS.multGammaC m)) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

/-! ### Comparability on compact sets for entire functions with simple zeros -/

section Compact

variable {F : ℂ → ℂ}

theorem exists_upper_on_compact (hF : Differentiable ℂ F) (hne : ∃ t, F t = 0) {K : Set ℂ}
    (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, ‖F z‖ ≤ c * min 1 (infDist z {t | F t = 0}) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hcl : IsClosed {t | F t = 0} := isClosed_eq hF.continuous continuous_const
  have hZne : ({t | F t = 0} : Set ℂ).Nonempty := hne
  have hB : IsCompact (closedBall (0 : ℂ) (r + 1)) := isCompact_closedBall _ _
  have hder : Continuous (deriv F) := by
    have := hF.contDiff (n := 1)
    exact this.continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := hB.exists_bound_of_continuousOn hder.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  refine ⟨|M| + |L| + 1, by positivity, fun z hz ↦ ?_⟩
  have hMa := le_abs_self M
  have hLa := le_abs_self L
  by_cases hd : 1 ≤ infDist z {t | F t = 0}
  · rw [min_eq_left hd]
    have := hM z hz
    have := abs_nonneg M
    have := abs_nonneg L
    linarith
  · push Not at hd
    rw [min_eq_right hd.le]
    obtain ⟨γ, hγ, hγd⟩ := hcl.exists_infDist_eq_dist hZne z
    have hγz : dist z γ < 1 := hγd ▸ hd
    have hzb : z ∈ closedBall (0 : ℂ) (r + 1) := by
      have := hr hz
      rw [mem_closedBall] at this ⊢; linarith
    have hγb : γ ∈ closedBall (0 : ℂ) (r + 1) := by
      have := hr hz
      rw [mem_closedBall, dist_zero_right] at this ⊢
      have h2 := norm_sub_norm_le γ z
      rw [dist_eq_norm] at hγz
      rw [norm_sub_rev γ z] at h2
      linarith
    have hlip := (convex_closedBall (0 : ℂ) (r + 1)).norm_image_sub_le_of_norm_deriv_le
      (f := F) (C := L) (fun x _ ↦ hF x) (fun x hx ↦ hL x hx) hγb hzb
    have hγ0 : F γ = 0 := hγ
    rw [hγ0, sub_zero, ← dist_eq_norm] at hlip
    rw [hγd]
    have hdnn : 0 ≤ dist z γ := dist_nonneg
    calc ‖F z‖ ≤ L * dist z γ := hlip
      _ ≤ (|M| + |L| + 1) * dist z γ := by gcongr; linarith [abs_nonneg M]

theorem exists_lower_local (hF : Differentiable ℂ F) (hs : ∀ t, F t = 0 → deriv F t ≠ 0) (z : ℂ) :
    ∃ V ∈ 𝓝 z, ∃ c : ℝ, 0 < c ∧ ∀ y ∈ V, c * min 1 (infDist y {t | F t = 0}) ≤ ‖F y‖ := by
  by_cases h0 : F z = 0
  · have hg : Continuous (dslope F z) := by
      have h := (differentiableOn_dslope (s := (Set.univ : Set ℂ)) (c := z) (f := F)
        Filter.univ_mem).2 hF.differentiableOn
      rw [← continuousOn_univ]
      exact h.continuousOn
    have hgz : dslope F z z ≠ 0 := by rw [dslope_same]; exact hs z h0
    have hpos : 0 < ‖dslope F z z‖ / 2 := by positivity
    have hnb : {y | ‖dslope F z z‖ / 2 < ‖dslope F z y‖} ∈ 𝓝 z := by
      have := (hg.norm.tendsto z).eventually (lt_mem_nhds (show ‖dslope F z z‖ / 2 <
        ‖dslope F z z‖ by linarith [norm_pos_iff.2 hgz]))
      exact this
    refine ⟨_, hnb, ‖dslope F z z‖ / 2, hpos, fun y hy ↦ ?_⟩
    have hmul := sub_smul_dslope F z y
    rw [h0, sub_zero, smul_eq_mul] at hmul
    have hd : infDist y {t | F t = 0} ≤ ‖y - z‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem h0
    have hm : min 1 (infDist y {t | F t = 0}) ≤ ‖y - z‖ := (min_le_right _ _).trans hd
    calc ‖dslope F z z‖ / 2 * min 1 (infDist y {t | F t = 0})
        ≤ ‖dslope F z y‖ * ‖y - z‖ := by
          have : (0 : ℝ) ≤ min 1 (infDist y {t | F t = 0}) := le_min zero_le_one infDist_nonneg
          exact mul_le_mul hy.le hm this (norm_nonneg _)
      _ = ‖F y‖ := by rw [← hmul, norm_mul, mul_comm]
  · have hpos : 0 < ‖F z‖ / 2 := by have := norm_pos_iff.2 h0; positivity
    have hnb : {y | ‖F z‖ / 2 < ‖F y‖} ∈ 𝓝 z :=
      (hF.continuous.norm.tendsto z).eventually (lt_mem_nhds (by
        have := norm_pos_iff.2 h0; linarith))
    refine ⟨_, hnb, ‖F z‖ / 2, hpos, fun y hy ↦ ?_⟩
    have : min 1 (infDist y {t | F t = 0}) ≤ 1 := min_le_left _ _
    have h2 : ‖F z‖ / 2 * min 1 (infDist y {t | F t = 0}) ≤ ‖F z‖ / 2 := by
      calc _ ≤ ‖F z‖ / 2 * 1 := by gcongr
        _ = _ := mul_one _
    exact h2.trans (le_of_lt hy)

theorem exists_lower_on_compact (hF : Differentiable ℂ F) (hs : ∀ t, F t = 0 → deriv F t ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ K, c * min 1 (infDist z {t | F t = 0}) ≤ ‖F z‖ := by
  refine hK.induction_on (p := fun S ↦ ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S,
    c * min 1 (infDist z {t | F t = 0}) ≤ ‖F z‖) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨c, hc, h⟩
    exact ⟨c, hc, fun z hz ↦ h z (hST hz)⟩
  · rintro S T ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    refine ⟨min c c', lt_min hc hc', fun z hz ↦ ?_⟩
    have hm : (0 : ℝ) ≤ min 1 (infDist z {t | F t = 0}) := le_min zero_le_one infDist_nonneg
    rcases hz with hz | hz
    · exact le_trans (by gcongr; exact min_le_left _ _) (h z hz)
    · exact le_trans (by gcongr; exact min_le_right _ _) (h' z hz)
  · intro x _
    obtain ⟨V, hV, c, hc, h⟩ := exists_lower_local hF hs x
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, c, hc, h⟩

theorem comparable_on_compact (hF : Differentiable ℂ F) (hs : ∀ t, F t = 0 → deriv F t ≠ 0)
    (hne : ∃ t, F t = 0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z ∈ K,
      c₁ * min 1 (infDist z {t | F t = 0}) ≤ ‖F z‖ ∧
        ‖F z‖ ≤ c₂ * min 1 (infDist z {t | F t = 0}) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_lower_on_compact hF hs hK
  obtain ⟨c₂, hc₂, h₂⟩ := exists_upper_on_compact hF hne hK
  exact ⟨c₁, c₂, hc₁, hc₂, fun z hz ↦ ⟨h₁ z hz, h₂ z hz⟩⟩

end Compact

/-! ### Generic helpers -/

theorem finite_bounds {ι : Type*} {S : Set ι} (hS : S.Finite) (f : ι → ℝ)
    (hf : ∀ x ∈ S, 0 < f x) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ ∀ x ∈ S, u₁ ≤ f x ∧ f x ≤ u₂ := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | @insert a s ha hs ih =>
    obtain ⟨u₁, u₂, h1, h2, h⟩ := ih (fun x hx ↦ hf x (Set.mem_insert_of_mem _ hx))
    have hfa := hf a (Set.mem_insert _ _)
    refine ⟨min u₁ (f a), max u₂ (f a), lt_min h1 hfa, lt_max_of_lt_right hfa, fun x hx ↦ ?_⟩
    rcases hx with rfl | hx
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h x hx).1, (h x hx).2.trans (le_max_left _ _)⟩

theorem min_one_infDist_congr {S T : Set ℂ} (hS : S.Nonempty) (hT : T.Nonempty) (z : ℂ)
    (h : ∀ x ∈ S, x ∉ T → 1 ≤ dist z x) (h' : ∀ x ∈ T, x ∉ S → 1 ≤ dist z x) :
    min 1 (infDist z S) = min 1 (infDist z T) := by
  have key : ∀ {S T : Set ℂ}, T.Nonempty → (∀ x ∈ T, x ∉ S → 1 ≤ dist z x) →
      min 1 (infDist z S) ≤ min 1 (infDist z T) := by
    intro S T hT h'
    refine le_min (min_le_left _ _) ?_
    rw [le_infDist hT]
    intro y hy
    by_cases hyS : y ∈ S
    · exact (min_le_right _ _).trans (infDist_le_dist_of_mem hyS)
    · exact (min_le_left _ _).trans (h' y hy hyS)
  exact le_antisymm (key hT h') (key hS h)

theorem le_infDist_add_infDist {S T : Set ℂ} (hS : S.Nonempty) (hT : T.Nonempty) {η : ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ T, η ≤ dist x y) (z : ℂ) : η ≤ infDist z S + infDist z T := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < η - (infDist z S + infDist z T) := by linarith
  obtain ⟨x, hxS, hx⟩ := (Metric.infDist_lt_iff hS).1
    (show infDist z S < infDist z S + (η - (infDist z S + infDist z T)) / 2 by linarith)
  have h1 : η ≤ infDist x T := (le_infDist hT).2 fun y hy ↦ h x hxS y hy
  have h2 := infDist_le_infDist_add_dist (x := x) (y := z) (s := T)
  rw [dist_comm] at hx
  linarith

/-- `(z - β)/(z - a) → 1` as `z → ∞`. -/
theorem tendsto_sub_div_sub (β a : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - β) / (z - a)) (cocompact ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ ↦ z - a) (cocompact ℂ) (cocompact ℂ) :=
    (Homeomorph.subRight a).isClosedEmbedding.tendsto_cocompact
  have h2 : Tendsto (fun z : ℂ ↦ (z - a)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have := tendsto_inv₀_cobounded (α := ℂ)
    rw [← Metric.cobounded_eq_cocompact] at h1 ⊢
    exact this.comp h1
  have h3 := (tendsto_const_nhds (x := a - β)).mul h2
  have h4 := (tendsto_const_nhds (x := (1 : ℂ))).add h3
  simp only [mul_zero, add_zero] at h4
  refine h4.congr' ?_
  have : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ a := by
    have := (isCompact_singleton (x := a)).compl_mem_cocompact
    filter_upwards [this] with z hz
    simpa using hz
  filter_upwards [this] with z hz
  have : z - a ≠ 0 := sub_ne_zero.2 hz
  field_simp
  ring

end Comparable

end FF
