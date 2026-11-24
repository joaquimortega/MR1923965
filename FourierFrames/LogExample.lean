/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import FourierFrames.Construction
import FourierFrames.LogExample.Basic
import FourierFrames.LogExample.Phase
import FourierFrames.LogExample.Potential
import FourierFrames.LogExample.Estimate
import FourierFrames.HB.Comparable
import FourierFrames.Theorem1.Sufficiency

/-!
# M06 — the example `Λ = {k + log⁺|k|}` of p. 798 and the sharpness of Landau's inequality

See `blueprint/M06_LogExample.md`.

* §1  the points `λ_k = k + log⁺|k|`, their gaps, separation, counting;
* §2  invariance of sampling / complete interpolation under real translations;
* §3  the step density `m` whose barycentre sequence is `Λ + 1/2` exactly;
* §4  the potential estimate `U(z) = π Im z + κ Re z + O(1)` for `Im z ≥ 0`;
* §5  the Hermite–Biehler function `E` with `H(E) = PW` and zero set `Λ + 1/2`;
* §6  Theorem E at the phase level `π/2`: sampling and complete interpolation;
* §7  the main statements `logExample_count`, `logExample_isCompleteInterpolating`,
  `landau_sharp`.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace FF

/-! ## §5  The Hermite–Biehler function -/

/-- The function `E` of the example: `H(E) = PW`, no real zeros, zero set of `E + E^*` equal to
`Λ + 1/2`, with a phase function. -/
theorem exists_E_logExample (hPW : PaleyWienerThm) :
    ∃ E : ℂ → ℂ, IsHB E ∧ (∀ x : ℝ, E x ≠ 0) ∧ HEEqPW E ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im →
        c * Real.exp (Real.pi * z.im) ≤ ‖E z‖ ∧ ‖E z‖ ≤ C * Real.exp (Real.pi * z.im)) ∧
      (∀ z : ℂ, E z + fstar E z = 0 ↔ ∃ γ ∈ (fun x : ℝ ↦ x + 1 / 2) '' logExample, z = (γ : ℂ)) ∧
      ∃ φ : ℝ → ℝ, IsPhaseFunction E φ := by
  obtain ⟨CU, hCU⟩ := logDensity_U_estimate
  obtain ⟨E, hHB, h0, hcomp, hzero, φ, hφ, -⟩ := exists_hb_of_density_phase
    (m := logDensity) (a := 1 / 10) (b := 20) measurable_logDensity (by norm_num)
    (fun t ↦ (logDensity_bounds t).1) (fun t ↦ (logDensity_bounds t).2) tendsto_logDensity
    ⟨logKappa, CU, hCU⟩
  refine ⟨E, hHB, h0, heEqPW_of_comparable hPW hHB hcomp, hcomp, ?_, φ, hφ⟩
  rwa [multGamma_logDensity] at hzero

/-! ## §6  Theorem E at the phase level `π/2` -/

theorem re_eq_norm_mul_cos {E : ℂ → ℂ} {φ : ℝ → ℝ} (hφ : IsPhaseFunction E φ) (x : ℝ) :
    (E x).re = ‖E x‖ * Real.cos (φ x) := by
  have h := hφ.2 x
  conv_lhs => rw [h]
  have : Complex.exp (-(I * (φ x : ℂ))) = Complex.exp (((-φ x : ℝ) : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [Complex.re_ofReal_mul, this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem phaseLevel_eq_of_zero_set {E : ℂ → ℂ} {φ : ℝ → ℝ} {Γ : Set ℝ}
    (h0 : ∀ x : ℝ, E x ≠ 0) (hφ : IsPhaseFunction E φ)
    (hΓ : ∀ z : ℂ, E z + fstar E z = 0 ↔ ∃ γ ∈ Γ, z = (γ : ℂ)) :
    phaseLevel φ (Real.pi / 2) = Γ := by
  ext x
  have h1 : x ∈ Γ ↔ E x + fstar E x = 0 := by
    rw [hΓ]
    constructor
    · intro h; exact ⟨x, h, rfl⟩
    · rintro ⟨γ, hγ, hx⟩
      have : x = γ := by exact_mod_cast hx
      rwa [this]
  rw [h1, fstar_ofReal]
  have h2 : E x + conj (E x) = ((2 * (E x).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  rw [h2, Complex.ofReal_eq_zero, re_eq_norm_mul_cos hφ x]
  have hn : ‖E x‖ ≠ 0 := norm_ne_zero_iff.2 (h0 x)
  simp only [phaseLevel, Set.mem_ofPred_eq]
  rw [show 2 * (‖E x‖ * Real.cos (φ x)) = 0 ↔ Real.cos (φ x) = 0 by
    constructor
    · intro h; have := mul_eq_zero.1 (by linarith : ‖E x‖ * Real.cos (φ x) = 0)
      exact this.resolve_left hn
    · intro h; rw [h]; ring]
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩

theorem norm_sAlpha_eq (E : ℂ → ℂ) (x : ℝ) :
    ‖Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * E x -
      Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) * fstar E x‖ = 2 * |(E x).re| := by
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have h2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  rw [h1, h2, fstar_ofReal]
  have : Complex.I * E x - -Complex.I * conj (E x) = Complex.I * ((2 * (E x).re : ℝ) : ℂ) := by
    rw [neg_mul, sub_neg_eq_add, ← mul_add, Complex.add_conj]
  rw [this, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  simp

/-- `E + E^*` is not in `H(E)`: `|E + E^*| = 2|E||cos φ|` is not square integrable on `ℝ`,
because `φ' ≃ 1`. -/
theorem not_memHE_sAlpha (hPW : PaleyWienerThm) (hE : TheoremE) {E : ℂ → ℂ} {φ : ℝ → ℝ}
    (hHB : IsHB E) (h0 : ∀ x : ℝ, E x ≠ 0) (hEPW : HEEqPW E) (hφ : IsPhaseFunction E φ)
    (hcomp : ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im →
      c * Real.exp (Real.pi * z.im) ≤ ‖E z‖ ∧ ‖E z‖ ≤ C * Real.exp (Real.pi * z.im)) :
    ¬ MemHE E (fun z ↦ Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * E z -
      Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) * fstar E z) := by
  intro hS
  set S : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * E z -
      Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) * fstar E z with hSdef
  obtain ⟨c, Cc, hc, hcC⟩ := hcomp
  have hEreal : ∀ x : ℝ, c ≤ ‖E x‖ ∧ ‖E x‖ ≤ Cc := fun x ↦ by
    have := hcC (x : ℂ) (by simp)
    simpa using this
  have hCc : 0 < Cc := lt_of_lt_of_le hc ((hEreal 0).1.trans (hEreal 0).2)
  obtain ⟨cφ, hcφ, hge⟩ := HEEqPW.phaseDeriv_mul_sq_ge hE hHB hEPW
  obtain ⟨Cφ, hle⟩ := HEEqPW.phaseDeriv_mul_sq_le hPW hE hHB hEPW
  have hCφ : 0 < Cφ := lt_of_lt_of_le hcφ ((hge 0).trans (hle 0))
  have hderiv : ∀ x : ℝ, HasDerivAt φ (phaseDeriv E x) x := IsPhaseFunction.hasDerivAt hHB.1 h0 hφ
  have hpos : ∀ x : ℝ, 0 < ‖E x‖ := fun x ↦ norm_pos_iff.2 (h0 x)
  have hNpos : ∀ x : ℝ, 0 < ‖E x‖ ^ 2 := fun x ↦ by have := hpos x; positivity
  have hm1 : ∀ x : ℝ, cφ / Cc ^ 2 ≤ phaseDeriv E x := fun x ↦ by
    have h2 : ‖E x‖ ^ 2 ≤ Cc ^ 2 := by
      have := (hEreal x).2; nlinarith [hpos x]
    calc cφ / Cc ^ 2 ≤ cφ / ‖E x‖ ^ 2 := div_le_div_of_nonneg_left hcφ.le (hNpos x) h2
      _ ≤ phaseDeriv E x := by rw [div_le_iff₀ (hNpos x)]; linarith [hge x]
  have hM1 : ∀ x : ℝ, phaseDeriv E x ≤ Cφ / c ^ 2 := fun x ↦ by
    have h2 : c ^ 2 ≤ ‖E x‖ ^ 2 := by
      have := (hEreal x).1; nlinarith
    calc phaseDeriv E x ≤ Cφ / ‖E x‖ ^ 2 := by rw [le_div_iff₀ (hNpos x)]; linarith [hle x]
      _ ≤ Cφ / c ^ 2 := div_le_div_of_nonneg_left hCφ.le (by positivity) h2
  have hcont : Continuous (fun x : ℝ ↦ phaseDeriv E x) := by
    have hEc : Continuous E := hHB.1.continuous
    have hdc : Continuous (deriv E) := (hHB.1.contDiff (n := 1)).continuous_deriv le_rfl
    unfold phaseDeriv
    refine (Complex.continuous_im.comp ?_).neg
    exact (hdc.comp Complex.continuous_ofReal).div (hEc.comp Complex.continuous_ofReal) h0
  have hM1pos : 0 < Cφ / c ^ 2 := by positivity
  -- lower bound for the `L²` mass on `[0, T]`
  have hlow : ∀ T : ℝ, 0 ≤ T →
      ENNReal.ofReal (4 * c ^ 2 * (((cφ / Cc ^ 2) * T / 2 - 1 / 2) / (Cφ / c ^ 2))) ≤
        pwNormSq S := by
    intro T hT
    have hI := LogEx.integral_cos_sq_phase_ge hderiv hcont hM1pos hm1 hM1 hT
    have hcos : Continuous (fun x : ℝ ↦ Real.cos (φ x) ^ 2) :=
      (Real.continuous_cos.comp hφ.1).pow 2
    calc ENNReal.ofReal (4 * c ^ 2 * (((cφ / Cc ^ 2) * T / 2 - 1 / 2) / (Cφ / c ^ 2)))
        ≤ ENNReal.ofReal (∫ x in Ioc (0 : ℝ) T, 4 * c ^ 2 * Real.cos (φ x) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul]
          have : 0 < 4 * c ^ 2 := by positivity
          exact (mul_le_mul_of_nonneg_left hI this.le)
      _ = ∫⁻ x in Ioc (0 : ℝ) T, ENNReal.ofReal (4 * c ^ 2 * Real.cos (φ x) ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact ((continuous_const.mul hcos).continuousOn.integrableOn_Icc).mono_set
              Ioc_subset_Icc_self
          · exact Filter.Eventually.of_forall fun x ↦ by positivity
      _ ≤ ∫⁻ x in Ioc (0 : ℝ) T, ‖S x‖ₑ ^ 2 := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [enorm_sq_eq_ofReal]
          apply ENNReal.ofReal_le_ofReal
          have hn := norm_sAlpha_eq E x
          have hre : (E x).re = ‖E x‖ * Real.cos (φ x) := re_eq_norm_mul_cos hφ x
          have : ‖S x‖ = 2 * (‖E x‖ * |Real.cos (φ x)|) := by
            rw [hSdef]; simp only []; rw [hn, hre, abs_mul, abs_of_nonneg (norm_nonneg _)]
          rw [this]
          have h1 : c ^ 2 ≤ ‖E x‖ ^ 2 := by have := (hEreal x).1; nlinarith
          have h2 : |Real.cos (φ x)| ^ 2 = Real.cos (φ x) ^ 2 := sq_abs _
          calc 4 * c ^ 2 * Real.cos (φ x) ^ 2 ≤ 4 * ‖E x‖ ^ 2 * Real.cos (φ x) ^ 2 := by
                gcongr
            _ = (2 * (‖E x‖ * |Real.cos (φ x)|)) ^ 2 := by rw [mul_pow, mul_pow, h2]; ring
      _ ≤ pwNormSq S := setLIntegral_le_lintegral _ _
  have hfin : pwNormSq S ≠ ⊤ := pwNormSq_ne_top ((hEPW.1 S).1 hS)
  -- choose `T` large
  set K : ℝ := 4 * c ^ 2 * ((cφ / Cc ^ 2) / 2 / (Cφ / c ^ 2)) with hK
  set K' : ℝ := 4 * c ^ 2 * ((1 / 2) / (Cφ / c ^ 2)) with hK'
  have hKpos : 0 < K := by positivity
  set T : ℝ := ((pwNormSq S).toReal + K') / K + 1 with hT
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ((pwNormSq S).toReal + K') / K := by
      apply div_nonneg _ hKpos.le
      have : 0 ≤ K' := by positivity
      positivity
    linarith
  have hlow' := hlow T hT0
  have hval : 4 * c ^ 2 * (((cφ / Cc ^ 2) * T / 2 - 1 / 2) / (Cφ / c ^ 2)) = K * T - K' := by
    rw [hK, hK']; ring
  have hgt : (pwNormSq S).toReal < K * T - K' := by
    have : K * T = (pwNormSq S).toReal + K' + K := by
      rw [hT]; field_simp
    linarith
  rw [hval] at hlow'
  have := (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hgt
  exact absurd hlow' (not_le.2 this)

theorem eq_zero_of_pwNormSq_eq_zero {f : ℂ → ℂ} (hf : MemPW f) (h : pwNormSq f = 0) :
    ∀ z, f z = 0 := by
  have hcont : Continuous (fun x : ℝ ↦ f x) := hf.1.continuous.comp Complex.continuous_ofReal
  have hmeas : Measurable (fun x : ℝ ↦ ‖f x‖ₑ ^ 2) := by
    exact hcont.measurable.eNorm.pow_const 2
  have h1 := (lintegral_eq_zero_iff hmeas).1 h
  have h2 : (fun x : ℝ ↦ f x) =ᵐ[volume] (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [h1] with x hx
    simpa using hx
  have h3 : (fun x : ℝ ↦ f x) = fun _ ↦ (0 : ℂ) :=
    (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 h2
  have h4 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine ht.frequently ?_
    exact Filter.Eventually.frequently (Filter.Eventually.of_forall fun x ↦ congrFun h3 x)
  have h5 : Set.EqOn f 0 Set.univ :=
    ((hf.1.differentiableOn (s := Set.univ)).analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (Set.mem_univ 0) h4
  intro z
  exact h5 (Set.mem_univ z)

theorem orthWeight_bounds (hPW : PaleyWienerThm) (hE : TheoremE) {E : ℂ → ℂ}
    (hHB : IsHB E) (hEPW : HEEqPW E) :
    ∃ wl wu : ℝ≥0, 0 < wl ∧ 0 < wu ∧ ∀ γ : ℝ, (wl : ℝ≥0∞) ≤ orthWeight E γ ∧
      orthWeight E γ ≤ wu := by
  obtain ⟨cφ, hcφ, hge⟩ := HEEqPW.phaseDeriv_mul_sq_ge hE hHB hEPW
  obtain ⟨Cφ, hle⟩ := HEEqPW.phaseDeriv_mul_sq_le hPW hE hHB hEPW
  have hCφ : 0 < Cφ := lt_of_lt_of_le hcφ ((hge 0).trans (hle 0))
  refine ⟨(Real.pi / Cφ).toNNReal, (Real.pi / cφ).toNNReal, ?_, ?_, fun γ ↦ ?_⟩
  · simpa using div_pos Real.pi_pos hCφ
  · simpa using div_pos Real.pi_pos hcφ
  · have hd : 0 < phaseDeriv E γ * ‖E γ‖ ^ 2 := lt_of_lt_of_le hcφ (hge γ)
    unfold orthWeight
    constructor
    · change ENNReal.ofReal (Real.pi / Cφ) ≤ _
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left Real.pi_pos.le hd (hle γ))
    · change _ ≤ ENNReal.ofReal (Real.pi / cφ)
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left Real.pi_pos.le hcφ (hge γ))

/-- From `H(E) = PW`, `|E| ≃ 1` on `ℝ`, `φ_E' |E|² ≃ 1`, `E + E^* ∉ H(E)`: the zero set of
`E + E^*` is sampling and complete interpolating for `PW`. -/
theorem sampling_cis_of_zero_set (hPW : PaleyWienerThm) (hE : TheoremE) {E : ℂ → ℂ} {φ : ℝ → ℝ}
    {Γ : Set ℝ} (hHB : IsHB E) (h0 : ∀ x : ℝ, E x ≠ 0) (hEPW : HEEqPW E)
    (hφ : IsPhaseFunction E φ)
    (hcomp : ∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im →
      c * Real.exp (Real.pi * z.im) ≤ ‖E z‖ ∧ ‖E z‖ ≤ C * Real.exp (Real.pi * z.im))
    (hΓ : ∀ z : ℂ, E z + fstar E z = 0 ↔ ∃ γ ∈ Γ, z = (γ : ℂ)) :
    IsSampling Γ ∧ IsCompleteInterpolating Γ := by
  have hlev := phaseLevel_eq_of_zero_set h0 hφ hΓ
  have hstrict : IsStrictHB E := HEEqPW.isStrictHB hHB hEPW
  have hnot := not_memHE_sAlpha hPW hE hHB h0 hEPW hφ hcomp
  obtain ⟨hnorm, hinterp⟩ := hE E hstrict h0 φ hφ (Real.pi / 2) hnot
  rw [hlev] at hnorm hinterp
  subst hlev
  obtain ⟨wl, wu, hwl, hwu, hw⟩ := orthWeight_bounds hPW hE hHB hEPW
  obtain ⟨c1, C1, hc1, hnE⟩ := hEPW.2
  have hwl0 : (wl : ℝ≥0∞) ≠ 0 := by exact_mod_cast hwl.ne'
  have hc10 : (c1 : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc1.ne'
  have hsumle : ∀ f : ℂ → ℂ, MemPW f →
      (wl : ℝ≥0∞) * sampleSum (phaseLevel φ (Real.pi / 2)) f ≤ heNormSq E f ∧
        heNormSq E f ≤ wu * sampleSum (phaseLevel φ (Real.pi / 2)) f := by
    intro f hf
    rw [hnorm f (hEPW.1 f |>.2 hf), sampleSum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    constructor
    · exact tsum_le_tsum fun γ ↦ by gcongr; exact (hw _).1
    · exact tsum_le_tsum fun γ ↦ by gcongr; exact (hw _).2
  refine ⟨⟨c1 / wu, C1 / wl, by positivity, fun f hf ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · have h1 := (hnE f hf).1
    have h2 := (hsumle f hf).2
    have h3 : (c1 : ℝ≥0∞) * pwNormSq f ≤ wu * sampleSum (phaseLevel φ (Real.pi / 2)) f :=
      h1.trans h2
    have e : ((c1 / wu : ℝ≥0) : ℝ≥0∞) * pwNormSq f = ((c1 : ℝ≥0∞) * pwNormSq f) / wu := by
      rw [ENNReal.coe_div hwu.ne', div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [e]
    exact ENNReal.div_le_of_le_mul' h3
  · have h1 := (hnE f hf).2
    have h2 := (hsumle f hf).1
    have h3 : (wl : ℝ≥0∞) * sampleSum (phaseLevel φ (Real.pi / 2)) f ≤ C1 * pwNormSq f :=
      h2.trans h1
    have e : ((C1 / wl : ℝ≥0) : ℝ≥0∞) * pwNormSq f = ((C1 : ℝ≥0∞) * pwNormSq f) / wl := by
      rw [ENNReal.coe_div hwl.ne', div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [e, ENNReal.le_div_iff_mul_le (Or.inl hwl0) (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact h3
  · intro a ha
    have hfin : ∑' γ : ↑(phaseLevel φ (Real.pi / 2)), orthWeight E γ * ‖a γ‖ₑ ^ 2 < ∞ := by
      calc _ ≤ ∑' γ : ↑(phaseLevel φ (Real.pi / 2)), (wu : ℝ≥0∞) * ‖a γ‖ₑ ^ 2 :=
            tsum_le_tsum fun γ ↦ by gcongr; exact (hw _).2
        _ = wu * ∑' γ : ↑(phaseLevel φ (Real.pi / 2)), ‖a γ‖ₑ ^ 2 := ENNReal.tsum_mul_left
        _ < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top ha
    obtain ⟨f, hf, hfa⟩ := hinterp a hfin
    refine ⟨f, ⟨(hEPW.1 f).1 hf, hfa⟩, ?_⟩
    rintro g ⟨hg, hga⟩
    have hd : MemPW (f - g) := ((hEPW.1 f).1 hf).sub hg
    have hz : sampleSum (phaseLevel φ (Real.pi / 2)) (f - g) = 0 := by
      unfold sampleSum
      refine tsum_eq_zero_iff.2 fun γ ↦ ?_
      have := hfa γ γ.2
      have h2 := hga γ γ.2
      simp [this, h2]
    have h1 := (hsumle _ hd).2
    rw [hz, mul_zero] at h1
    have h3 := (hnE _ hd).1
    have h4 : (c1 : ℝ≥0∞) * pwNormSq (f - g) = 0 := le_antisymm (h3.trans h1) bot_le
    have h5 : pwNormSq (f - g) = 0 := (mul_eq_zero.1 h4).resolve_left hc10
    funext z
    have := eq_zero_of_pwNormSq_eq_zero hd h5 z
    have h6 : f z = g z := by simpa [sub_eq_zero] using this
    exact h6.symm

/-! ## §7  Main statements -/

theorem logExample_shift_sampling_cis (hPW : PaleyWienerThm) (hE : TheoremE) :
    IsSampling ((fun x : ℝ ↦ x + 1 / 2) '' logExample) ∧
      IsCompleteInterpolating ((fun x : ℝ ↦ x + 1 / 2) '' logExample) := by
  obtain ⟨E, hHB, h0, hEPW, hcomp, hzero, φ, hφ⟩ := exists_E_logExample hPW
  exact sampling_cis_of_zero_set hPW hE hHB h0 hEPW hφ hcomp hzero

/-- **The example of p. 798**: `{k + log⁺|k|}` is a complete interpolating sequence. -/
theorem logExample_isCompleteInterpolating (hPW : PaleyWienerThm) (hE : TheoremE) :
    IsCompleteInterpolating logExample :=
  isCompleteInterpolating_of_image_add (1 / 2) (logExample_shift_sampling_cis hPW hE).2

theorem logExample_isSampling (hPW : PaleyWienerThm) (hE : TheoremE) :
    IsSampling logExample :=
  isSampling_of_image_add (1 / 2) (logExample_shift_sampling_cis hPW hE).1

theorem finite_logExample_inter_Ioc_pos (R : ℝ) : (logExample ∩ Ioc 0 R).Finite := by
  refine ((Set.finite_Icc (1 : ℤ) ⌈R⌉).image logLam).subset ?_
  rintro _ ⟨⟨k, rfl⟩, h0, hR⟩
  have hk := (logLam_pos_iff k).1 h0
  refine ⟨k, ⟨hk, ?_⟩, rfl⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : logLam k ≤ R := hR
  rw [logLam_of_one_le hk] at hR
  have := Real.log_nonneg hk1
  have : (k : ℝ) ≤ R := by linarith
  exact_mod_cast this.trans (Int.le_ceil R)

/-- **Landau's inequality is best possible** (p. 798): `{k + log⁺|k|}` is a separated sampling
sequence for which the logarithmic term cannot be removed. -/
theorem landau_sharp (hPW : PaleyWienerThm) (hE : TheoremE) :
    IsSeparated logExample ∧ IsSampling logExample ∧
      ∀ A : ℝ, A < 1 → ¬ ∃ B : ℝ, ∀ a b : ℝ, a < b →
        ENNReal.ofReal (b - a - A * Real.posLog (b - a) - B) ≤
          ((logExample ∩ Ioc a b).encard : ℝ≥0∞) := by
  refine ⟨logExample_isSeparated, logExample_isSampling hPW hE, ?_⟩
  intro A hA ⟨B, hB⟩
  obtain ⟨C, hC⟩ := logExample_count
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 le_rfl).1
  set x : ℝ := (|B| + C + 1) / (1 - A) + 1 with hx
  have hxpos : 1 ≤ x := by
    have : 0 ≤ (|B| + C + 1) / (1 - A) := by positivity
    linarith
  have hxA : |B| + C + 1 < (1 - A) * x := by
    have : (1 - A) * ((|B| + C + 1) / (1 - A)) = |B| + C + 1 := by field_simp
    rw [hx]; nlinarith
  set R : ℝ := Real.exp x with hRdef
  have hRge : 1 ≤ R := by rw [hRdef]; exact Real.one_le_exp (by linarith)
  have hlogR : Real.log R = x := Real.log_exp x
  have hpl : Real.posLog R = x := by
    rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hRge), hlogR]
  have h := hB 0 R (by linarith)
  rw [sub_zero, hpl, ← Set.Finite.cast_ncard_eq (finite_logExample_inter_Ioc_pos R)] at h
  have h2 : R - A * x - B ≤ ((logExample ∩ Ioc 0 R).ncard : ℝ) := by
    have h' : ENNReal.ofReal (R - A * x - B) ≤ ((logExample ∩ Ioc 0 R).ncard : ℝ≥0∞) := by
      simpa using h
    have := (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 h'
    simpa using this
  have h3 := (hC R hRge).1
  rw [abs_le] at h3
  rw [hlogR] at h3
  have : |B| ≥ B := le_abs_self B
  nlinarith [h3.2]

end FF
