/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import FourierFrames.Construction.Companion

/-!
# `E = A - iB ∈ \overline{HB}` (aux file for `Construction.lean`, M07 §2)

The polynomial approximants of `A` and `B`, comparability of `B`, and the construction
`exists_hb_of_density` of `E ∈ \overline{HB}` from a density satisfying the shift condition.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace FF

/-! ## `E ∈ \overline{HB}` and the main construction -/

section Main

variable {m : ℝ → ℝ} {a b : ℝ}

/-- The real polynomial `A_R(z) = ∏_{|j| ≤ R} (1 - z/γ_j)`. -/
def polyA (m : ℝ → ℝ) (R : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.Icc (-(R : ℤ)) R, (1 - z / (OCS.multBary m j : ℂ))

/-- The real polynomial `B_R(z) = A_R(z - 1/2) P(z) / Q(z)`, written without division:
`∏_{|j| < N} ((-1/γ_j)(z - β_j)) · ∏_{N ≤ |j| ≤ R} (1 - (z - 1/2)/γ_j)`. -/
def polyB (m : ℝ → ℝ) (N R : ℕ) (z : ℂ) : ℂ :=
  (∏ j ∈ Finset.Ioo (-(N : ℤ)) N, ((-1 / (OCS.multBary m j : ℂ)) * (z - (compBeta m N j : ℂ)))) *
    ∏ j ∈ Finset.Icc (-(R : ℤ)) R \ Finset.Ioo (-(N : ℤ)) N,
      (1 - (z - 1 / 2) / (OCS.multBary m j : ℂ))

/-- The exponent `c_R = ∑_{|j| ≤ R} 1/γ_j - κ`. -/
def polyExp (m : ℝ → ℝ) (R : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc (-(R : ℤ)) R, 1 / OCS.multBary m j) - OCS.multKappa m

theorem multBary_ne_zero (hw : OCS.IsMultWeight m a b) (j : ℤ) : OCS.multBary m j ≠ 0 :=
  fun h ↦ OCS.zero_notMem_multGamma hw ⟨j, h⟩

theorem one_sub_div_eq (hw : OCS.IsMultWeight m a b) (j : ℤ) (w : ℂ) :
    1 - w / (OCS.multBary m j : ℂ) = (-1 / (OCS.multBary m j : ℂ)) * (w - OCS.multBary m j) := by
  have : (OCS.multBary m j : ℂ) ≠ 0 := by exact_mod_cast multBary_ne_zero hw j
  field_simp
  ring

theorem Ioo_subset_Icc {N R : ℕ} (hNR : N ≤ R) :
    Finset.Ioo (-(N : ℤ)) N ⊆ Finset.Icc (-(R : ℤ)) R := by
  intro j hj
  rw [Finset.mem_Ioo] at hj
  rw [Finset.mem_Icc]
  omega

theorem polyA_eq_prod (hw : OCS.IsMultWeight m a b) (R : ℕ) (z : ℂ) :
    polyA m R z = ∏ j ∈ Finset.Icc (-(R : ℤ)) R,
      ((-1 / (OCS.multBary m j : ℂ)) * (z - OCS.multBary m j)) := by
  unfold polyA
  exact Finset.prod_congr rfl fun j _ ↦ one_sub_div_eq hw j z

theorem polyB_eq_prod (hw : OCS.IsMultWeight m a b) {N R : ℕ} (hNR : N ≤ R) (z : ℂ) :
    polyB m N R z = ∏ j ∈ Finset.Icc (-(R : ℤ)) R,
      ((-1 / (OCS.multBary m j : ℂ)) * (z - (compBeta m N j : ℂ))) := by
  unfold polyB
  rw [← Finset.prod_sdiff (Ioo_subset_Icc hNR), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_sdiff] at hj
  rw [compBeta_of_not_lt hj.2, one_sub_div_eq hw]
  push_cast
  ring

/-- For `R ≥ N`: `polyB · Q = polyA(· - 1/2) · P`, i.e. `B_R = A_R(z - 1/2) P/Q`. -/
theorem polyB_mul_Q (hw : OCS.IsMultWeight m a b) {N R : ℕ} (hNR : N ≤ R) (z : ℂ) :
    polyB m N R z * ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)) =
      polyA m R (z - 1 / 2) * ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ)) := by
  unfold polyB polyA
  have hsub := Ioo_subset_Icc hNR
  rw [← Finset.prod_sdiff hsub (f := fun j : ℤ ↦ (1 - (z - 1 / 2) / (OCS.multBary m j : ℂ)))]
  have e : ∀ j ∈ Finset.Ioo (-(N : ℤ)) N, (1 - (z - 1 / 2) / (OCS.multBary m j : ℂ)) =
      (-1 / (OCS.multBary m j : ℂ)) * (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)) := by
    intro j _
    rw [one_sub_div_eq hw]
    push_cast
    ring_nf
  rw [Finset.prod_congr rfl e]
  set X := ∏ j ∈ Finset.Icc (-(R : ℤ)) R \ Finset.Ioo (-(N : ℤ)) N,
    (1 - (z - 1 / 2) / (OCS.multBary m j : ℂ))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

theorem prod_Icc_eq_prod_fin (R : ℕ) (f : ℤ → ℂ) :
    ∏ j ∈ Finset.Icc (-(R : ℤ)) R, f j = ∏ k : Fin (2 * R + 1), f ((k : ℕ) - (R : ℤ)) := by
  symm
  refine Finset.prod_bij (fun k _ ↦ ((k : ℕ) : ℤ) - R) (fun k _ ↦ ?_) (fun k _ l _ h ↦ ?_)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Icc]; have := k.isLt; omega
  · apply Fin.ext; omega
  · rw [Finset.mem_Icc] at hj
    exact ⟨⟨(j + R).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem polyA_conj (hw : OCS.IsMultWeight m a b) (R : ℕ) (z : ℂ) :
    polyA m R (conj z) = conj (polyA m R z) := by
  rw [polyA_eq_prod hw, polyA_eq_prod hw, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [map_sub, map_div₀, Complex.conj_ofReal]

theorem polyB_conj (hw : OCS.IsMultWeight m a b) {N R : ℕ} (hNR : N ≤ R) (z : ℂ) :
    polyB m N R (conj z) = conj (polyB m N R z) := by
  rw [polyB_eq_prod hw hNR, polyB_eq_prod hw hNR, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [map_sub, map_div₀, Complex.conj_ofReal]

/-- `A_R` and `B_R` have interlacing real zeros (`γ_j < β_j < γ_{j+1}`) and equal leading
coefficients, so for every `λ > 0`, `A_R - i λ B_R ∈ \overline{HB}` (`im_prod_div_pos'`). -/
theorem isHB_polyA_sub_polyB (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {R : ℕ}
    (hNR : N ≤ R) {lam : ℝ} (hlam : 0 < lam) :
    IsHB (fun z ↦ polyA m R z - Complex.I * lam * polyB m N R z) := by
  have hAd : Differentiable ℂ (polyA m R) := by
    intro z
    rw [show polyA m R = fun z ↦ ∏ j ∈ Finset.Icc (-(R : ℤ)) R,
      ((-1 / (OCS.multBary m j : ℂ)) * (z - OCS.multBary m j)) from
      funext (polyA_eq_prod hw R)]
    fun_prop
  have hBd : Differentiable ℂ (polyB m N R) := by
    intro z
    rw [show polyB m N R = fun z ↦ ∏ j ∈ Finset.Icc (-(R : ℤ)) R,
      ((-1 / (OCS.multBary m j : ℂ)) * (z - (compBeta m N j : ℂ))) from
      funext (polyB_eq_prod hw hNR)]
    fun_prop
  have hc : ∀ j : ℤ, (-1 / (OCS.multBary m j : ℂ)) ≠ 0 := fun j ↦ by
    have : (OCS.multBary m j : ℂ) ≠ 0 := by exact_mod_cast multBary_ne_zero hw j
    simp [this]
  have hA0 : ∀ z : ℂ, 0 < z.im → polyA m R z ≠ 0 := by
    intro z hz
    rw [polyA_eq_prod hw, Finset.prod_ne_zero_iff]
    intro j _
    refine mul_ne_zero (hc j) ?_
    intro h
    have := congrArg Complex.im h
    simp at this; linarith
  have him : ∀ z : ℂ, 0 < z.im → 0 < (polyB m N R z / polyA m R z).im := by
    intro z hz
    have hq : polyB m N R z / polyA m R z =
        ∏ j ∈ Finset.Icc (-(R : ℤ)) R, ((z - (compBeta m N j : ℂ)) / (z - OCS.multBary m j)) := by
      rw [polyB_eq_prod hw hNR, polyA_eq_prod hw, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_div_mul_left _ _ (hc j)]
    rw [hq, prod_Icc_eq_prod_fin]
    refine im_prod_div_pos' (n := 2 * R) (a := fun k ↦ OCS.multBary m ((k : ℕ) - (R : ℤ)))
      (b := fun k ↦ compBeta m N ((k : ℕ) - (R : ℤ))) (fun k ↦ ?_) (fun k ↦ ?_) hz
    · exact (compBeta_interlace hw hN _).1
    · have := (compBeta_interlace hw hN (((k : ℕ) : ℤ) - R)).2
      simp only [Fin.val_succ, Fin.val_castSucc]
      convert this using 3
      push_cast; ring
  exact isHB_of_im_div_pos hAd hBd (polyA_conj hw R) (polyB_conj hw hNR) hA0 him hlam

theorem exp_mul_polyA (R : ℕ) (z : ℂ) :
    Complex.exp (OCS.multBeta m 0 + polyExp m R * z) * polyA m R z =
      Complex.exp (-(OCS.multKappa m : ℂ) * z + OCS.multBeta m 0) *
        ∏ j ∈ Finset.Icc (-(R : ℤ)) R,
          OCS.genusOneFactor (OCS.multBary m j : ℂ) ((OCS.multBary m j : ℂ)⁻¹) z := by
  unfold OCS.genusOneFactor polyA
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  have : (OCS.multBeta m 0 : ℂ) + polyExp m R * z =
      (-(OCS.multKappa m : ℂ) * z + OCS.multBeta m 0) +
        ∑ j ∈ Finset.Icc (-(R : ℤ)) R, z * (OCS.multBary m j : ℂ)⁻¹ := by
    unfold polyExp
    push_cast
    rw [← Finset.mul_sum]
    simp only [one_div]
    ring
  rw [this, Complex.exp_add]
  ring

/-- `e^{β + c_R z} A_R(z) → A(z)` locally uniformly (symmetric partial products of the genus-one
product `OCS.multF`). -/
theorem tendsto_polyA (hw : OCS.IsMultWeight m a b) :
    TendstoLocallyUniformly
      (fun (R : ℕ) (z : ℂ) ↦ Complex.exp (OCS.multBeta m 0 + polyExp m R * z) * polyA m R z)
      (genA m) atTop := by
  have h := Limits.tendstoLU_partial_prod hw
  have hc : Continuous (OCS.canonicalProd (OCS.multGammaC m) (fun w ↦ w⁻¹)) :=
    (OCS.differentiable_canonicalProd (OCS.isGenusOneData_multGammaC hw)).continuous
  have h2 := Limits.tendstoLU_const_mul (e := fun z ↦ Complex.exp (-(OCS.multKappa m : ℂ) * z +
    OCS.multBeta m 0)) (by fun_prop) h hc
  have e : (fun (R : ℕ) (z : ℂ) ↦
      Complex.exp (OCS.multBeta m 0 + polyExp m R * z) * polyA m R z) = fun (R : ℕ) (z : ℂ) ↦
      Complex.exp (-(OCS.multKappa m : ℂ) * z + OCS.multBeta m 0) *
        ∏ j ∈ Finset.Icc (-(R : ℤ)) R,
          OCS.genusOneFactor (OCS.multBary m j : ℂ) ((OCS.multBary m j : ℂ)⁻¹) z :=
    funext fun R ↦ funext fun z ↦ exp_mul_polyA R z
  rw [e]
  exact h2

theorem differentiable_polyB (m : ℝ → ℝ) (N R : ℕ) : Differentiable ℂ (polyB m N R) := by
  unfold polyB
  fun_prop

/-- `e^{β + c_R z} e^{-c_R/2} B_R(z) → B(z)` locally uniformly. -/
theorem tendsto_polyB (hw : OCS.IsMultWeight m a b) (N : ℕ) :
    TendstoLocallyUniformly
      (fun (R : ℕ) (z : ℂ) ↦ Complex.exp (OCS.multBeta m 0 + polyExp m R * z) *
        Real.exp (-polyExp m R / 2) * polyB m N R z)
      (compB m N) atTop := by
  have hA := tendsto_polyA hw
  have hTr := hA.comp (fun z : ℂ ↦ z - 1 / 2) (by fun_prop)
  set P : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ)) with hP
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hlim : Continuous ((genA m) ∘ (fun z : ℂ ↦ z - 1 / 2)) :=
    (differentiable_genA hw).continuous.comp (by fun_prop)
  have h2 := Limits.tendstoLU_const_mul hPc hTr hlim
  refine Limits.tendstoLU_of_mul_prod (s := Finset.Ioo (-(N : ℤ)) N)
    (a := fun j ↦ ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)) (fun R ↦ ?_) (differentiable_compB hw N) ?_
  · have := differentiable_polyB m N R
    fun_prop
  · have hlimeq : (fun z : ℂ ↦ compB m N z * ∏ j ∈ Finset.Ioo (-(N : ℤ)) N,
        (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))) =
        fun z ↦ P z * ((genA m) ∘ (fun z : ℂ ↦ z - 1 / 2)) z := by
      funext z
      rw [compB_mul_Q hw N z]
      simp only [Function.comp, hP]
      ring
    rw [hlimeq]
    refine Limits.tendstoLU_congr_eventually h2 ?_
    filter_upwards [eventually_ge_atTop N] with R hR
    funext z
    have hq := polyB_mul_Q hw hR z
    have hexp : Complex.exp (OCS.multBeta m 0 + polyExp m R * (z - 1 / 2)) =
        Complex.exp (OCS.multBeta m 0 + polyExp m R * z) *
          ((Real.exp (-polyExp m R / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [Function.comp, hP]
    calc P z * (Complex.exp (OCS.multBeta m 0 + polyExp m R * (z - 1 / 2)) *
          polyA m R (z - 1 / 2))
        = Complex.exp (OCS.multBeta m 0 + polyExp m R * (z - 1 / 2)) *
          (polyA m R (z - 1 / 2) * P z) := by ring
      _ = _ := by
        rw [hexp]
        simp only [hP] at hq ⊢
        rw [← hq]
        ring

/-! ### Comparability of `B` -/

/-- `Γ + 1/2`. -/
def compZ₁ (m : ℝ → ℝ) : Set ℂ := (fun w : ℂ ↦ w + 1 / 2) '' OCS.multGammaC m

theorem compZ₁_eq (hw : OCS.IsMultWeight m a b) :
    compZ₁ m = {t | genA m (t - 1 / 2) = 0} := by
  ext t
  simp only [compZ₁, Set.mem_image, Set.mem_ofPred_eq, genA_eq_zero_iff hw, OCS.mem_multGammaC_iff]
  constructor
  · rintro ⟨w, ⟨γ, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨j, by ring⟩
  · rintro ⟨j, hj⟩
    exact ⟨(OCS.multBary m j : ℂ), ⟨_, ⟨j, rfl⟩, rfl⟩, by rw [← hj]; ring⟩

theorem infDist_compZ₁ (z : ℂ) :
    infDist z (compZ₁ m) = infDist (z - 1 / 2) (OCS.multGammaC m) := by
  have hiso : Isometry (fun w : ℂ ↦ w + 1 / 2) := (IsometryEquiv.addRight (1 / 2 : ℂ)).isometry
  have := Metric.infDist_image hiso (x := z - 1 / 2) (t := OCS.multGammaC m)
  rw [sub_add_cancel] at this
  exact this

theorem range_compBeta_eq (hw : OCS.IsMultWeight m a b) (N : ℕ) :
    (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)) = {t | compB m N t = 0} := by
  ext t
  simp only [Set.mem_range, Set.mem_ofPred_eq, compB_eq_zero_iff hw N t]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩

theorem exists_far (m : ℝ → ℝ) (N : ℕ) :
    ∃ ρ₀ : ℝ, ∀ z : ℂ, ρ₀ ≤ ‖z‖ →
      (∀ j ∈ Finset.Ioo (-(N : ℤ)) N, 1 ≤ ‖z - (compBeta m N j : ℂ)‖ ∧
        1 ≤ ‖z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖) ∧
      ‖(∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ))) /
          (∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))) - 1‖
        ≤ 1 / 2 := by
  have h : Tendsto (fun z : ℂ ↦ ∏ j ∈ Finset.Ioo (-(N : ℤ)) N,
      ((z - (compBeta m N j : ℂ)) / (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))))
      (cocompact ℂ) (𝓝 1) := by
    have := tendsto_finsetProd (Finset.Ioo (-(N : ℤ)) N)
      (fun j _ ↦ Comparable.tendsto_sub_div_sub (compBeta m N j : ℂ)
        ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))
    simpa using this
  have hev := (Metric.tendsto_nhds.1 h) (1 / 2) (by norm_num)
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hev
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max (r + 1) (1 + ∑ j ∈ Finset.Ioo (-(N : ℤ)) N,
    (‖(compBeta m N j : ℂ)‖ + ‖((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖)),
    fun z hz ↦ ⟨fun j hj ↦ ?_, ?_⟩⟩
  · have h1 : ‖(compBeta m N j : ℂ)‖ + ‖((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖ ≤
        ∑ j ∈ Finset.Ioo (-(N : ℤ)) N,
          (‖(compBeta m N j : ℂ)‖ + ‖((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖) :=
      Finset.single_le_sum (f := fun j ↦ ‖(compBeta m N j : ℂ)‖ +
        ‖((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖) (fun j _ ↦ by positivity) hj
    have h2 := le_max_right (r + 1) (1 + ∑ j ∈ Finset.Ioo (-(N : ℤ)) N,
      (‖(compBeta m N j : ℂ)‖ + ‖((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖))
    have h3 := norm_sub_norm_le z (compBeta m N j : ℂ)
    have h4 := norm_sub_norm_le z ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)
    have h5 := norm_nonneg (compBeta m N j : ℂ)
    have h6 := norm_nonneg ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)
    constructor <;> linarith
  · have hzK : z ∉ K := fun hzK ↦ by
      have := hr hzK
      rw [mem_closedBall, dist_zero_right] at this
      have := le_max_left (r + 1) (1 + ∑ j ∈ Finset.Ioo (-(N : ℤ)) N,
        (‖(compBeta m N j : ℂ)‖ + ‖((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖))
      linarith
    have := hKs hzK
    rw [Set.mem_ofPred_eq, dist_eq_norm, Finset.prod_div_distrib] at this
    exact this.le

/-- `e^{U(z - 1/2)}` is bounded above and below on compact sets. -/
theorem expU_bounds_on_compact (hw : OCS.IsMultWeight m a b) {K : Set ℂ} (hK : IsCompact K) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ 0 < u₂ ∧ ∀ z ∈ K,
      u₁ ≤ Real.exp (OCS.multU m 0 (z - 1 / 2)) ∧ Real.exp (OCS.multU m 0 (z - 1 / 2)) ≤ u₂ := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := norm_genA_comparable hw
  have hFd : Differentiable ℂ (fun w ↦ genA m (w - 1 / 2)) := differentiable_genA_shift hw
  have hFs : ∀ t, genA m (t - 1 / 2) = 0 → deriv (fun w ↦ genA m (w - 1 / 2)) t ≠ 0 := by
    intro t ht
    have : deriv (fun w ↦ genA m (w - 1 / 2)) t = deriv (genA m) (t - 1 / 2) :=
      deriv_comp_sub_const (f := genA m) (a := 1 / 2) (x := t)
    rw [this]
    exact genA_simple hw ht
  have hne : ∃ t, genA m (t - 1 / 2) = 0 :=
    ⟨(OCS.multBary m 0 : ℂ) + 1 / 2, by
      rw [add_sub_cancel_right, genA_eq_zero_iff hw]; exact ⟨0, rfl⟩⟩
  obtain ⟨d₁, d₂, hd₁, _, hd⟩ := Comparable.comparable_on_compact hFd hFs hne hK
  have hset : {t | genA m (t - 1 / 2) = 0} = compZ₁ m := (compZ₁_eq hw).symm
  have hcl : IsClosed (compZ₁ m) := by
    rw [← hset]; exact isClosed_eq hFd.continuous continuous_const
  -- the finite set `K ∩ Z₁`
  have hfin : (K ∩ compZ₁ m).Finite := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have h1 := (OCS.isGenusOneData_multGammaC hw).finite_inter_ball (R + 1)
    refine ((h1.image (fun w : ℂ ↦ w + 1 / 2))).subset ?_
    rintro t ⟨htK, w, hwΓ, rfl⟩
    refine ⟨w, ⟨hwΓ, ?_⟩, rfl⟩
    have := hR htK
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_ball_zero_iff]
    have h2 : ‖w‖ ≤ ‖w + 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := by
      have := norm_sub_le (w + 1 / 2) (1 / 2 : ℂ)
      simpa using this
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith
  obtain ⟨v₁, v₂, hv₁, hv₂, hv⟩ := Comparable.finite_bounds hfin
    (fun z ↦ Real.exp (OCS.multU m 0 (z - 1 / 2))) (fun z _ ↦ Real.exp_pos _)
  refine ⟨min v₁ (d₁ / c₂), max v₂ (d₂ / c₁), lt_min hv₁ (by positivity),
    lt_max_of_lt_left hv₂, fun z hz ↦ ?_⟩
  by_cases hzZ : z ∈ compZ₁ m
  · obtain ⟨h1, h2⟩ := hv z ⟨hz, hzZ⟩
    exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_left _ _)⟩
  · have hw1 : 0 < infDist z (compZ₁ m) := by
      have hne' : (compZ₁ m).Nonempty := by rw [← hset]; exact hne
      exact (hcl.notMem_iff_infDist_pos hne').1 hzZ
    have hm : 0 < min 1 (infDist z (compZ₁ m)) := lt_min one_pos hw1
    obtain ⟨hd1, hd2⟩ := hd z hz
    rw [hset] at hd1 hd2
    obtain ⟨hc1, hc2⟩ := hc (z - 1 / 2)
    rw [← infDist_compZ₁] at hc1 hc2
    have hE := Real.exp_pos (OCS.multU m 0 (z - 1 / 2))
    set E := Real.exp (OCS.multU m 0 (z - 1 / 2))
    set w₁ := min 1 (infDist z (compZ₁ m))
    set a₁ := ‖genA m (z - 1 / 2)‖
    constructor
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ hc₂]
      nlinarith [mul_pos hE hm]
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hc₁]
      nlinarith [mul_pos hE hm]

/-- Far from the origin, the truncated distances to `compZ₁` and to the `β_j` agree. -/
private lemma min_infDist_compZ₁_eq (N : ℕ) (z : ℂ)
    (hSig : ∀ j ∈ Finset.Ioo (-(N : ℤ)) N, 1 ≤ ‖z - (compBeta m N j : ℂ)‖ ∧
      1 ≤ ‖z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)‖) :
    min 1 (infDist z (compZ₁ m)) =
      min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) := by
  have hΓBne : (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hZne : (compZ₁ m).Nonempty := ⟨_, ⟨(OCS.multBary m 0 : ℂ), ⟨_, ⟨0, rfl⟩, rfl⟩, rfl⟩⟩
  refine Comparable.min_one_infDist_congr hZne hΓBne z ?_ ?_
  · rintro x ⟨w, ⟨γ, ⟨j, rfl⟩, rfl⟩, rfl⟩ hx
    by_cases hj : j ∈ Finset.Ioo (-(N : ℤ)) N
    · rw [dist_eq_norm]
      have := (hSig j hj).2
      push_cast at this ⊢
      exact this
    · exfalso
      apply hx
      refine ⟨j, ?_⟩
      change ((compBeta m N j : ℝ) : ℂ) = (OCS.multBary m j : ℂ) + 1 / 2
      rw [compBeta_of_not_lt hj]; push_cast; ring
  · rintro x ⟨j, rfl⟩ hx
    by_cases hj : j ∈ Finset.Ioo (-(N : ℤ)) N
    · rw [dist_eq_norm]; exact (hSig j hj).1
    · exfalso
      apply hx
      refine ⟨(OCS.multBary m j : ℂ), ⟨_, ⟨j, rfl⟩, rfl⟩, ?_⟩
      change (OCS.multBary m j : ℂ) + 1 / 2 = ((compBeta m N j : ℝ) : ℂ)
      rw [compBeta_of_not_lt hj]; push_cast; ring

/-- `|B| ≃ e^{U(z - 1/2)} min(1, dist(z, {β_j}))` on `Im z ≥ 0`. -/
theorem norm_compB_comparable (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ, 0 ≤ z.im →
      c₁ * Real.exp (OCS.multU m 0 (z - 1 / 2)) *
          min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) ≤
        ‖compB m N z‖ ∧
      ‖compB m N z‖ ≤ c₂ * Real.exp (OCS.multU m 0 (z - 1 / 2)) *
          min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := norm_genA_comparable hw
  obtain ⟨ρ₀, hfar⟩ := exists_far m N
  have hK : IsCompact (closedBall (0 : ℂ) ρ₀) := isCompact_closedBall _ _
  obtain ⟨u₁, u₂, hu₁, hu₂, hu⟩ := expU_bounds_on_compact hw hK
  have hne : ∃ t, compB m N t = 0 :=
    ⟨(compBeta m N 0 : ℂ), (compB_eq_zero_iff hw N _).2 ⟨0, rfl⟩⟩
  obtain ⟨e₁, e₂, he₁, he₂, he⟩ := Comparable.comparable_on_compact (differentiable_compB hw N)
    (fun t ht ↦ compB_simple hw hN ht) hne hK
  rw [← range_compBeta_eq hw N] at he
  refine ⟨min (c₁ / 2) (e₁ / u₂), max (3 * c₂ / 2) (e₂ / u₁),
    lt_min (by positivity) (by positivity), lt_max_of_lt_left (by positivity), fun z _ ↦ ?_⟩
  set wB := min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) with hwB
  set E := Real.exp (OCS.multU m 0 (z - 1 / 2))
  have hwB0 : 0 ≤ wB := le_min zero_le_one infDist_nonneg
  by_cases hz : ρ₀ ≤ ‖z‖
  · -- far region
    obtain ⟨hSig, hR⟩ := hfar z hz
    have hQ : ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h
      have := (hSig j hj).2
      rw [sub_eq_zero.1 h, sub_self, norm_zero] at this
      linarith
    have hBQ := compB_mul_Q hw N z
    set P := ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ))
    set Q := ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))
    have hBeq : compB m N z = genA m (z - 1 / 2) * (P / Q) := by
      rw [mul_div_assoc', eq_div_iff hQ]
      exact hBQ
    have hn : ‖compB m N z‖ = ‖genA m (z - 1 / 2)‖ * ‖P / Q‖ := by rw [hBeq, norm_mul]
    have hR1 : 1 / 2 ≤ ‖P / Q‖ := by
      have := norm_sub_norm_le (1 : ℂ) (P / Q)
      rw [norm_sub_rev] at this
      simp only [norm_one] at this
      linarith
    have hR2 : ‖P / Q‖ ≤ 3 / 2 := by
      have := norm_le_norm_add_norm_sub' (P / Q) 1
      simp only [norm_one] at this
      linarith
    -- the minima agree
    have hmin : min 1 (infDist z (compZ₁ m)) = wB := min_infDist_compZ₁_eq N z hSig
    obtain ⟨hc1, hc2⟩ := hc (z - 1 / 2)
    rw [← infDist_compZ₁, hmin] at hc1 hc2
    constructor
    · calc min (c₁ / 2) (e₁ / u₂) * E * wB ≤ (c₁ / 2) * E * wB := by gcongr; exact min_le_left _ _
        _ = (1 / 2) * (c₁ * E * wB) := by ring
        _ ≤ (1 / 2) * ‖genA m (z - 1 / 2)‖ := by linarith
        _ ≤ ‖genA m (z - 1 / 2)‖ * ‖P / Q‖ := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hR1 (norm_nonneg _)
        _ = _ := hn.symm
    · calc ‖compB m N z‖ = ‖genA m (z - 1 / 2)‖ * ‖P / Q‖ := hn
        _ ≤ ‖genA m (z - 1 / 2)‖ * (3 / 2) := mul_le_mul_of_nonneg_left hR2 (norm_nonneg _)
        _ ≤ (c₂ * E * wB) * (3 / 2) := by gcongr
        _ = (3 * c₂ / 2) * E * wB := by ring
        _ ≤ max (3 * c₂ / 2) (e₂ / u₁) * E * wB := by gcongr; exact le_max_left _ _
  · -- compact region
    push Not at hz
    have hzK : z ∈ closedBall (0 : ℂ) ρ₀ := by
      rw [mem_closedBall, dist_zero_right]; exact hz.le
    obtain ⟨hb1, hb2⟩ := he z hzK
    obtain ⟨hU1, hU2⟩ := hu z hzK
    rw [← hwB] at hb1 hb2
    constructor
    · calc min (c₁ / 2) (e₁ / u₂) * E * wB ≤ (e₁ / u₂) * E * wB := by
            gcongr; exact min_le_right _ _
        _ ≤ (e₁ / u₂) * u₂ * wB := by gcongr
        _ = e₁ * wB := by field_simp
        _ ≤ _ := hb1
    · calc ‖compB m N z‖ ≤ e₂ * wB := hb2
        _ = (e₂ / u₁) * u₁ * wB := by field_simp
        _ ≤ (e₂ / u₁) * E * wB := by gcongr
        _ ≤ max (3 * c₂ / 2) (e₂ / u₁) * E * wB := by gcongr; exact le_max_right _ _

/-- A real point where `A ≠ 0` and `B = 0`. -/
theorem exists_real_genA_ne_zero_compB_eq_zero (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) :
    ∃ x : ℝ, genA m (x : ℂ) ≠ 0 ∧ compB m N (x : ℂ) = 0 := by
  refine ⟨compBeta m N 0, ?_, (compB_eq_zero_iff hw N _).2 ⟨0, rfl⟩⟩
  rw [Ne, genA_eq_zero_iff hw]
  rintro ⟨j, hj⟩
  have hj' : compBeta m N 0 = OCS.multBary m j := by exact_mod_cast hj
  obtain ⟨h1, h2⟩ := compBeta_interlace hw hN 0
  have hmono := (OCS.strictMono_multBary hw).monotone
  rcases le_or_gt j 0 with h | h
  · have := hmono h; linarith
  · have := hmono (show (1 : ℤ) ≤ j by omega); rw [zero_add] at h2; linarith

/-- `A - i λ B ∈ \overline{HB}` for every `λ > 0`. -/
theorem isHB_genA_sub_lam_compB (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {lam : ℝ}
    (hlam : 0 < lam) :
    IsHB (fun z ↦ genA m z - Complex.I * lam * compB m N z) := by
  have hA := tendsto_polyA hw
  have hB := tendsto_polyB hw N
  have hBc : Continuous (compB m N) := (differentiable_compB hw N).continuous
  have h1 := Limits.tendstoLU_const_mul (e := fun _ : ℂ ↦ Complex.I * lam) (by fun_prop) hB hBc
  have h2 := hA.sub h1
  have hseq : ∀ k : ℕ, IsHB (fun z ↦ Complex.exp (OCS.multBeta m 0 + polyExp m (k + N) * z) *
      (polyA m (k + N) z - Complex.I * ((lam * Real.exp (-polyExp m (k + N) / 2) : ℝ) : ℂ) *
        polyB m N (k + N) z)) := fun k ↦
    (isHB_cexp_real_linear (OCS.multBeta m 0 : ℂ) (polyExp m (k + N))).mul
      (isHB_polyA_sub_polyB hw hN (Nat.le_add_left N k) (mul_pos hlam (Real.exp_pos _)))
  have h3 := Limits.tendstoLU_comp_filter h2 (g := fun k : ℕ ↦ k + N)
    (tendsto_atTop_mono (fun k ↦ Nat.le_add_right k N) tendsto_id)
  obtain ⟨x, hx1, hx2⟩ := exists_real_genA_ne_zero_compB_eq_zero hw hN
  refine IsHB.of_tendstoLocallyUniformly hseq (Limits.tendstoLU_congr_eventually h3
    (Eventually.of_forall fun k ↦ ?_)) ⟨x, ?_⟩
  · funext z
    simp only [Pi.sub_apply]
    push_cast
    ring
  · simpa [hx2] using hx1

/-- **`E = A - iB ∈ \overline{HB}`** (replaces Meĭman's theorem), via the real polynomials
`A_R = ∏_{|j| ≤ R} (1 - z/γ_j)` and the locally uniform limit
`e^{β + (S_R - κ) z} (A_R - i e^{-(S_R - κ)/2} B_R) → A - iB`. -/
theorem isHB_compE (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) :
    IsHB (compE m N) := by
  have := isHB_genA_sub_lam_compB hw hN one_pos
  have e : compE m N = fun z ↦ genA m z - Complex.I * ((1 : ℝ) : ℂ) * compB m N z := by
    funext z; simp [compE]
  rw [e]; exact this

/-- `E_κ = e^{-κ z}(A - i e^{κ/2} B) ∈ \overline{HB}`: `A - i λ B ∈ \overline{HB}` for every `λ > 0`
(the proof of `isHB_compE` gives this, via `isHB_polyA_sub_polyB` for any positive multiplier),
and `e^{-κ z}` is a real entire factor (`isHB_cexp_real_linear`, `IsHB.mul`). -/
theorem isHB_compEκ (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) (κ : ℝ) :
    IsHB (compEκ m κ N) := by
  have h := (isHB_cexp_real_linear 0 (-κ)).mul
    (isHB_genA_sub_lam_compB hw hN (Real.exp_pos (κ / 2)))
  convert h using 2 with z
  unfold compEκ
  congr 2
  push_cast
  ring

/-- `E_κ + E_κ^* = 2 e^{-κ z} A`. -/
theorem compEκ_add_fstar (hw : OCS.IsMultWeight m a b) (κ : ℝ) (N : ℕ) (z : ℂ) :
    compEκ m κ N z + fstar (compEκ m κ N) z = 2 * Complex.exp (-((κ : ℂ) * z)) * genA m z := by
  have hz : conj (Complex.exp (-((κ : ℂ) * conj z))) = Complex.exp (-((κ : ℂ) * z)) := by
    rw [← Complex.exp_conj]; simp [map_neg, map_mul, Complex.conj_ofReal]
  simp only [fstar, compEκ, map_mul, map_sub, Complex.conj_I, hz,
    Complex.conj_ofReal]
  rw [genA_conj hw, compB_conj hw, Complex.conj_conj, Complex.conj_conj]
  ring

/-- `|E(z̄)|² - ...`: `E^* = A + i B`, hence `E + E^* = 2A`. -/
theorem fstar_compE (hw : OCS.IsMultWeight m a b) (N : ℕ) (z : ℂ) :
    fstar (compE m N) z = genA m z + Complex.I * compB m N z := by
  simp only [fstar, compE, map_sub, map_mul, Complex.conj_I]
  rw [genA_conj hw, compB_conj hw]
  simp only [Complex.conj_conj, neg_mul, sub_neg_eq_add]

/-- `|A|² + |B|² ≤ |E|² ≤ 2 (|A|² + |B|²)` on `Im z ≥ 0` (from `|E^*| ≤ |E|`). -/
theorem norm_compE_sq_bounds {N : ℕ} (hE : IsHB (compE m N)) (hw : OCS.IsMultWeight m a b)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ‖genA m z‖ ^ 2 + ‖compB m N z‖ ^ 2 ≤ ‖compE m N z‖ ^ 2 ∧
      ‖compE m N z‖ ^ 2 ≤ 2 * (‖genA m z‖ ^ 2 + ‖compB m N z‖ ^ 2) := by
  have hstar : ‖fstar (compE m N) z‖ ≤ ‖compE m N z‖ := by
    rcases hz.eq_or_lt with h | h
    · rw [norm_fstar]
      have : conj z = z := Complex.conj_eq_iff_im.2 h.symm
      rw [this]
    · exact hE.norm_fstar_le h
  have hpar := parallelogram_law_with_norm ℂ (genA m z) (Complex.I * compB m N z)
  have h1 : ‖Complex.I * compB m N z‖ = ‖compB m N z‖ := by simp
  have e1 : genA m z + Complex.I * compB m N z = fstar (compE m N) z := (fstar_compE hw N z).symm
  have e2 : genA m z - Complex.I * compB m N z = compE m N z := rfl
  rw [e1, e2, h1] at hpar
  have hs2 : ‖fstar (compE m N) z‖ ^ 2 ≤ ‖compE m N z‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hstar 2
  constructor <;> nlinarith

/-- Uniform separation of `Γ` and `Γ_B`. -/
theorem exists_eta (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 3 / 4 < OCS.multBary m (j + 1) - OCS.multBary m j) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ OCS.multGammaC m,
      ∀ y ∈ Set.range (fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)), η ≤ dist x y := by
  have hN' : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j :=
    fun j hj ↦ by linarith [hN j hj]
  set f : ℤ → ℝ := fun k ↦ min (compBeta m N k - OCS.multBary m k)
    (OCS.multBary m (k + 1) - compBeta m N k)
  have hfpos : ∀ k, 0 < f k := fun k ↦ by
    obtain ⟨h1, h2⟩ := compBeta_interlace hw hN' k
    exact lt_min (by linarith) (by linarith)
  obtain ⟨u₁, _, hu₁, -, hu⟩ := Comparable.finite_bounds
    (S := ((Finset.Ioo (-(N : ℤ)) N : Finset ℤ) : Set ℤ)) (Finset.finite_toSet _) f
    (fun k _ ↦ hfpos k)
  refine ⟨min (1 / 4) u₁, lt_min (by norm_num) hu₁, ?_⟩
  have hk : ∀ k : ℤ, min (1 / 4) u₁ ≤ f k := fun k ↦ by
    by_cases hkS : k ∈ Finset.Ioo (-(N : ℤ)) N
    · exact (min_le_right _ _).trans (hu k hkS).1
    · refine (min_le_left _ _).trans (le_min ?_ ?_)
      · rw [compBeta_of_not_lt hkS]; linarith
      · rw [compBeta_of_not_lt hkS]
        have : N ≤ |k| := by
          by_contra h; push Not at h
          exact hkS (Finset.mem_Ioo.2 (abs_lt.1 h))
        linarith [hN k this]
  rintro x ⟨_, ⟨j, rfl⟩, rfl⟩ y ⟨k, rfl⟩
  rw [Complex.dist_eq]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmono := (OCS.strictMono_multBary hw).monotone
  rcases le_or_gt j k with hjk | hjk
  · have := hmono hjk
    have h2 : f k ≤ compBeta m N k - OCS.multBary m k := min_le_left _ _
    rw [abs_sub_comm, abs_of_pos (by linarith [(compBeta_interlace hw hN' k).1])]
    linarith [hk k]
  · have := hmono (show k + 1 ≤ j by omega)
    have h2 : f k ≤ OCS.multBary m (k + 1) - compBeta m N k := min_le_right _ _
    rw [abs_of_pos (by linarith [(compBeta_interlace hw hN' k).2])]
    linarith [hk k]

/-- Two-sided bound `|E| ≃ e^{U}` on `Im z ≥ 0` for `E = A - iB`, from the comparability of `A`
and `B` and the separation of `Γ` and `Γ_B`. -/
private lemma compE_norm_bounds (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {η C : ℝ}
    (hη : 0 < η)
    (hηd : ∀ x ∈ OCS.multGammaC m,
      ∀ y ∈ Set.range (fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)), η ≤ dist x y)
    (hC : ∀ z : ℂ, 0 ≤ z.im → |OCS.multU m 0 (z - 1 / 2) - OCS.multU m 0 z| ≤ C) :
    ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im →
      c * Real.exp (OCS.multU m 0 z) ≤ ‖compE m N z‖ ∧
        ‖compE m N z‖ ≤ C * Real.exp (OCS.multU m 0 z) := by
  have hE := isHB_compE hw hN
  obtain ⟨cA₁, cA₂, hcA₁, hcA₂, hcA⟩ := norm_genA_comparable hw
  obtain ⟨cB₁, cB₂, hcB₁, hcB₂, hcB⟩ := norm_compB_comparable hw hN
  have hΓne : (OCS.multGammaC m).Nonempty := ⟨_, ⟨_, ⟨0, rfl⟩, rfl⟩⟩
  have hΓBne : (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hκ0 : 0 < min cA₁ (cB₁ * Real.exp (-C)) := lt_min hcA₁ (by positivity)
  have hm0 : 0 < min 1 (η / 2) := lt_min one_pos (by positivity)
  refine ⟨min cA₁ (cB₁ * Real.exp (-C)) * min 1 (η / 2), cA₂ + cB₂ * Real.exp C,
    by positivity, fun z hz ↦ ?_⟩
  obtain ⟨hA1, hA2⟩ := hcA z
  obtain ⟨hB1, hB2⟩ := hcB z hz
  have hCz := abs_le.1 (hC z hz)
  set U := OCS.multU m 0 z
  set U1 := OCS.multU m 0 (z - 1 / 2)
  have hEU : 0 < Real.exp U := Real.exp_pos _
  have e1 : Real.exp U1 ≤ Real.exp C * Real.exp U := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (-C) * Real.exp U ≤ Real.exp U1 := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  set mΓ := min 1 (infDist z (OCS.multGammaC m)) with hmΓ
  set mB := min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) with hmB
  have hmΓ0 : 0 ≤ mΓ := le_min zero_le_one infDist_nonneg
  have hmB0 : 0 ≤ mB := le_min zero_le_one infDist_nonneg
  have hmΓ1 : mΓ ≤ 1 := min_le_left _ _
  have hmB1 : mB ≤ 1 := min_le_left _ _
  have hsq := norm_compE_sq_bounds hE hw hz
  constructor
  · -- lower bound
    set κ := min cA₁ (cB₁ * Real.exp (-C))
    have hAl : κ * Real.exp U * mΓ ≤ ‖genA m z‖ := by
      refine le_trans ?_ hA1
      gcongr; exact min_le_left _ _
    have hBl : κ * Real.exp U * mB ≤ ‖compB m N z‖ := by
      refine le_trans ?_ hB1
      calc κ * Real.exp U * mB ≤ (cB₁ * Real.exp (-C)) * Real.exp U * mB := by
            gcongr; exact min_le_right _ _
        _ = cB₁ * (Real.exp (-C) * Real.exp U) * mB := by ring
        _ ≤ cB₁ * Real.exp U1 * mB := by gcongr
    have hmax : min 1 (η / 2) ≤ max mΓ mB := by
      by_contra hlt
      push Not at hlt
      have h1 : mΓ < min 1 (η / 2) := lt_of_le_of_lt (le_max_left _ _) hlt
      have h2 : mB < min 1 (η / 2) := lt_of_le_of_lt (le_max_right _ _) hlt
      have hd1 : infDist z (OCS.multGammaC m) < η / 2 := by
        by_contra hh; push Not at hh
        have : min (1 : ℝ) (η / 2) ≤ mΓ := by
          rw [hmΓ]; exact min_le_min le_rfl hh
        linarith
      have hd2 : infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)) < η / 2 := by
        by_contra hh; push Not at hh
        have : min (1 : ℝ) (η / 2) ≤ mB := by
          rw [hmB]; exact min_le_min le_rfl hh
        linarith
      have := Comparable.le_infDist_add_infDist hΓne hΓBne hηd z
      linarith
    set m₀ := min 1 (η / 2)
    have hAB : (κ * Real.exp U * m₀) ^ 2 ≤ ‖genA m z‖ ^ 2 + ‖compB m N z‖ ^ 2 := by
      have hk : 0 ≤ κ * Real.exp U := by positivity
      rcases le_max_iff.1 hmax with h | h
      · have : κ * Real.exp U * m₀ ≤ ‖genA m z‖ :=
          (mul_le_mul_of_nonneg_left h hk).trans hAl
        nlinarith [sq_nonneg ‖compB m N z‖, norm_nonneg (genA m z), mul_nonneg hk hm0.le]
      · have : κ * Real.exp U * m₀ ≤ ‖compB m N z‖ :=
          (mul_le_mul_of_nonneg_left h hk).trans hBl
        nlinarith [sq_nonneg ‖genA m z‖, norm_nonneg (compB m N z), mul_nonneg hk hm0.le]
    by_contra hcon
    push Not at hcon
    have h0 := norm_nonneg (compE m N z)
    nlinarith [hsq.1, mul_pos (mul_pos hκ0 hEU) hm0]
  · -- upper bound
    have hE1 : ‖compE m N z‖ ≤ ‖genA m z‖ + ‖compB m N z‖ := by
      unfold compE
      calc ‖genA m z - Complex.I * compB m N z‖ ≤ ‖genA m z‖ + ‖Complex.I * compB m N z‖ :=
            norm_sub_le _ _
        _ = _ := by simp
    have hAu : ‖genA m z‖ ≤ cA₂ * Real.exp U := by
      refine hA2.trans ?_
      calc cA₂ * Real.exp U * mΓ ≤ cA₂ * Real.exp U * 1 := by gcongr
        _ = _ := mul_one _
    have hBu : ‖compB m N z‖ ≤ cB₂ * Real.exp C * Real.exp U := by
      refine hB2.trans ?_
      calc cB₂ * Real.exp U1 * mB ≤ cB₂ * Real.exp U1 * 1 := by gcongr
        _ = cB₂ * Real.exp U1 := mul_one _
        _ ≤ cB₂ * (Real.exp C * Real.exp U) := by gcongr
        _ = _ := by ring
    calc ‖compE m N z‖ ≤ _ := hE1
      _ ≤ cA₂ * Real.exp U + cB₂ * Real.exp C * Real.exp U := add_le_add hAu hBu
      _ = _ := by ring

/-- **The phase construction of p. 801** (without phase asymptotics; replaces the first four
clauses of the README's `exists_hb_of_density`).  `hshift` is the condition
`U(z - 1/2) - U(z) = O(1)` on `Im z ≥ 0`, which is implied by `U - π Im z - κ Re z = O(1)` for some
real `κ` (with constant `2C + |κ|/2`). -/
theorem exists_hb_of_density (hm : Measurable m) (ha : 0 < a) (hlow : ∀ t, a ≤ m t)
    (hup : ∀ t, m t ≤ b) (hlim : Tendsto m (cocompact ℝ) (𝓝 1))
    (hshift : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 (z - 1 / 2) - OCS.multU m 0 z| ≤ C) :
    ∃ E : ℂ → ℂ, IsHB E ∧ (∀ x : ℝ, E x ≠ 0) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im →
        c * Real.exp (OCS.multU m 0 z) ≤ ‖E z‖ ∧ ‖E z‖ ≤ C * Real.exp (OCS.multU m 0 z)) ∧
      (∀ z : ℂ, E z + fstar E z = 0 ↔ ∃ γ ∈ OCS.multGamma m, z = (γ : ℂ)) := by
  have hw : OCS.IsMultWeight m a b := ⟨hm, ha, hlow, hup⟩
  obtain ⟨N, hN34⟩ := Gaps.exists_gap_index_strong hw hlim
  have hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j :=
    fun j hj ↦ by linarith [hN34 j hj]
  have hE := isHB_compE hw hN
  obtain ⟨η, hη, hηd⟩ := exists_eta hw hN34
  obtain ⟨C, hC⟩ := hshift
  refine ⟨compE m N, hE, ?_, ?_, ?_⟩
  · -- no real zeros
    intro x hx
    have hA : (genA m (x : ℂ)).im = 0 := by
      have := genA_conj hw (x : ℂ)
      rw [Complex.conj_ofReal] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have hB : (compB m N (x : ℂ)).im = 0 := by
      have := compB_conj hw N (x : ℂ)
      rw [Complex.conj_ofReal] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have hre := congrArg Complex.re hx
    have him := congrArg Complex.im hx
    simp only [compE, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, sub_neg_eq_add, Complex.zero_re, Complex.sub_im, Complex.mul_im,
      zero_add, Complex.zero_im] at hre him
    have hA0 : genA m (x : ℂ) = 0 := Complex.ext (by rw [Complex.zero_re]; linarith)
      (by rw [Complex.zero_im]; exact hA)
    have hB0 : compB m N (x : ℂ) = 0 := Complex.ext (by rw [Complex.zero_re]; linarith)
      (by rw [Complex.zero_im]; exact hB)
    obtain ⟨j, hj⟩ := (genA_eq_zero_iff hw _).1 hA0
    obtain ⟨k, hk⟩ := (compB_eq_zero_iff hw N _).1 hB0
    have := hηd _ ⟨_, ⟨j, rfl⟩, hj.symm⟩ _ ⟨k, hk.symm⟩
    rw [dist_self] at this
    linarith
  · exact compE_norm_bounds hw hN hη hηd hC
  · intro z
    rw [show compE m N z + fstar (compE m N) z = 2 * genA m z by
      rw [fstar_compE hw]; simp only [compE]; ring]
    simp only [mul_eq_zero, two_ne_zero, false_or, genA_eq_zero_iff hw]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨_, ⟨j, rfl⟩, hj⟩
    · rintro ⟨γ, ⟨j, rfl⟩, hj⟩; exact ⟨j, hj⟩

end Main

end FF
