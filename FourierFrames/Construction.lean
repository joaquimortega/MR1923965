/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import FourierFrames.Construction.Density
import FourierFrames.Construction.Translate

/-!
# M07 — The phase construction `E = A - iB` (p. 801)

See `blueprint/M07_Corollary2.md`, §2.

For a density `a ≤ m ≤ b` with `m → 1` at `±∞`, let `Γ = {γ_j}` be the barycentre sequence of
`[OS99, Lemma 3]` (`OCS.multGamma m`), `A = OCS.multF m 0` the associated real entire function with
simple zero set `Γ`, `B(z) = A(z - 1/2) P(z) / Q(z)` its companion (finitely many zeros moved so
that the zeros of `A` and `B` interlace) and `E = A - i B`.

* `exists_hb_of_density` (needs only the "shift" condition `U(z - 1/2) - U(z) = O(1)`): `E` is in
  `\overline{HB}`, has no real zeros, `|E| ≃ e^{U}` on `Im z ≥ 0` and `E + E^* = 2A` has zero
  set `Γ`.
* `exists_hb_of_density_phase` (needs `U - π Im z - κ Re z = O(1)` for some real `κ`): after the
  normalisation `E ↦ e^{-κ z} E`, `|E| ≃ e^{π Im z}`, and the phase of `E` satisfies
  `φ_E - π M → c₀` (`M = OCS.multPrim m`).  `κ ≠ 0` is the general case (M06).

**Deviation from `README.md` §4.**  The phase clause of the README's `exists_hb_of_density`
(for all `m → 1`) is not provable: it requires `U - π Im z - κ Re z` to be bounded (see the
blueprint, §0.2).
-/


open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace FF

/-! ## Phase asymptotics -/

section Phase

variable {m : ℝ → ℝ} {a b : ℝ}

/-- `U` is even in `Im z`. -/
theorem multU_conj' (m : ℝ → ℝ) (z : ℂ) : OCS.multU m 0 (conj z) = OCS.multU m 0 z :=
  OCS.multU_conj m 0 z

theorem genA_real (hw : OCS.IsMultWeight m a b) (x : ℝ) : (genA m (x : ℂ)).im = 0 := by
  have := genA_conj hw (x : ℂ)
  rw [Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.1 this.symm

theorem compB_real (hw : OCS.IsMultWeight m a b) (N : ℕ) (x : ℝ) :
    (compB m N (x : ℂ)).im = 0 := by
  have := compB_conj hw N (x : ℂ)
  rw [Complex.conj_ofReal] at this
  exact Complex.conj_eq_iff_im.1 this.symm

theorem no_common_zero (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {z : ℂ}
    (hA : genA m z = 0) (hB : compB m N z = 0) : False := by
  obtain ⟨j, hj⟩ := (genA_eq_zero_iff hw z).1 hA
  obtain ⟨k, hk⟩ := (compB_eq_zero_iff hw N z).1 hB
  have hjk : (OCS.multBary m j : ℂ) = (compBeta m N k : ℂ) := hj.symm.trans hk
  have : OCS.multBary m j = compBeta m N k := by exact_mod_cast hjk
  obtain ⟨h1, h2⟩ := compBeta_interlace hw hN k
  have hmono := (OCS.strictMono_multBary hw).monotone
  rcases le_or_gt j k with h | h
  · have := hmono h; linarith
  · have := hmono (show k + 1 ≤ j by omega); linarith

/-- `E_κ` has no real zeros. -/
theorem compEκ_ne_zero_real (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) (κ : ℝ)
    (x : ℝ) : compEκ m κ N (x : ℂ) ≠ 0 := by
  intro h
  unfold compEκ at h
  rcases mul_eq_zero.1 h with h | h
  · exact Complex.exp_ne_zero _ h
  have hA := genA_real hw x
  have hB := compB_real hw N x
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub, sub_neg_eq_add,
    Complex.zero_re, Complex.sub_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  have hl := Real.exp_pos (κ / 2)
  have hA0 : genA m (x : ℂ) = 0 := Complex.ext (by rw [Complex.zero_re]; nlinarith)
    (by rw [Complex.zero_im]; exact hA)
  have hB0 : compB m N (x : ℂ) = 0 := Complex.ext (by
      rw [Complex.zero_re]
      nlinarith)
    (by rw [Complex.zero_im]; exact hB)
  exact no_common_zero hw hN hA0 hB0

/-- `Re E_κ(x) = e^{-κ x} A(x)` on the real line. -/
theorem compEκ_re (hw : OCS.IsMultWeight m a b) (N : ℕ) (κ : ℝ) (x : ℝ) :
    (compEκ m κ N (x : ℂ)).re = Real.exp (-(κ * x)) * (genA m (x : ℂ)).re := by
  have hB := compB_real hw N x
  unfold compEκ
  rw [Complex.mul_re]
  have : (Complex.exp (-((κ : ℂ) * x))).im = 0 := by
    rw [show -((κ : ℂ) * x) = ((-(κ * x) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    exact Complex.ofReal_im _
  have hre : (Complex.exp (-((κ : ℂ) * x))).re = Real.exp (-(κ * x)) := by
    rw [show -((κ : ℂ) * x) = ((-(κ * x) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    exact Complex.ofReal_re _
  rw [this, hre, zero_mul, sub_zero, Complex.sub_re]
  have h0 : (Complex.I * ((Real.exp (κ / 2) : ℝ) : ℂ) * compB m N (x : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hB]
    ring
  rw [h0, sub_zero]

theorem isStrictHB_compEκ (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) (κ : ℝ) :
    IsStrictHB (compEκ m κ N) := by
  have hE := isHB_compEκ hw hN κ
  rcases hE.isStrictHB_or_fstar_eq with h | ⟨c, -, hcE⟩
  · exact h
  exfalso
  obtain ⟨x, hx1, -⟩ := exists_real_genA_ne_zero_compB_eq_zero hw hN
  -- at a zero of `A`: `E + E^* = 2 e^{-κ z} A = 0`
  have hsum := compEκ_add_fstar hw κ N
  have hγ : genA m (OCS.multBary m 0 : ℂ) = 0 := (genA_eq_zero_iff hw _).2 ⟨0, rfl⟩
  have h1 := hsum (OCS.multBary m 0 : ℂ)
  rw [hγ, mul_zero, hcE] at h1
  have hc1 : (1 + c) * compEκ m κ N (OCS.multBary m 0 : ℂ) = 0 := by linear_combination h1
  have hne := compEκ_ne_zero_real hw hN κ (OCS.multBary m 0)
  have : c = -1 := by
    have := (mul_eq_zero.1 hc1).resolve_right hne
    linear_combination this
  -- then `E + E^* = 0` identically, so `A ≡ 0`
  have h2 := hsum (x : ℂ)
  rw [hcE, this] at h2
  have : 2 * Complex.exp (-((κ : ℂ) * x)) * genA m (x : ℂ) = 0 := by rw [← h2]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) h
  · exact hx1 h

/-- Under `hU` (with the linear drift `κ`), `|A(z)| ≃ e^{π |Im z| + κ Re z} min(1, dist(z, Γ))` on
all of `ℂ`.  (`A e^{-κ z}` is the normalised generating function.) -/
theorem norm_genA_comparable_of_hU (hw : OCS.IsMultWeight m a b) {κ : ℝ}
    (hU : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ,
      c₁ * Real.exp (Real.pi * |z.im| + κ * z.re) * min 1 (infDist z (OCS.multGammaC m)) ≤
        ‖genA m z‖ ∧
      ‖genA m z‖ ≤
        c₂ * Real.exp (Real.pi * |z.im| + κ * z.re) * min 1 (infDist z (OCS.multGammaC m)) := by
  obtain ⟨C, hC⟩ := hU
  have hCall : ∀ z : ℂ, |OCS.multU m 0 z - (Real.pi * |z.im| + κ * z.re)| ≤ C := by
    intro z
    rcases le_total 0 z.im with h | h
    · rw [abs_of_nonneg h]; have := hC z h; rwa [sub_sub] at this
    · have := hC (conj z) (by simpa using h)
      rw [multU_conj'] at this
      simp only [Complex.conj_im, Complex.conj_re, mul_neg, sub_neg_eq_add] at this
      rw [abs_of_nonpos h]
      convert this using 2
      ring
  obtain ⟨c₁, c₂, hc₁, hc₂, hc⟩ := norm_genA_comparable hw
  refine ⟨c₁ * Real.exp (-C), c₂ * Real.exp C, by positivity, by positivity, fun z ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hc z
  have hb := abs_le.1 (hCall z)
  have e1 : Real.exp (-C) * Real.exp (Real.pi * |z.im| + κ * z.re) ≤
      Real.exp (OCS.multU m 0 z) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have e2 : Real.exp (OCS.multU m 0 z) ≤ Real.exp C * Real.exp (Real.pi * |z.im| + κ * z.re) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hm : 0 ≤ min 1 (infDist z (OCS.multGammaC m)) := le_min zero_le_one infDist_nonneg
  constructor
  · refine le_trans ?_ h1
    have : c₁ * (Real.exp (-C) * Real.exp (Real.pi * |z.im| + κ * z.re)) ≤
        c₁ * Real.exp (OCS.multU m 0 z) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right this hm]
  · refine h2.trans ?_
    have : c₂ * Real.exp (OCS.multU m 0 z) ≤
        c₂ * (Real.exp C * Real.exp (Real.pi * |z.im| + κ * z.re)) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right this hm]

/-- **Normal-family limit of the translates of `A`.**  If `|s_k| → ∞`, a subsequence of the
normalised translates `e^{-κ s_k} A(· + s_k)` converges locally uniformly to
`c e^{κ z} sin π(z - θ)` with `c ≠ 0` real (equivalently `A e^{-κ z}(· + s_k) → c sin π(· - θ)`;
the phase of `A` on `ℝ` is unaffected by the positive real factor `e^{κ x}`). -/
theorem genA_translate_limit (hw : OCS.IsMultWeight m a b)
    (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) {κ : ℝ}
    (hU : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C)
    {s : ℕ → ℝ} (hs : Tendsto (fun k ↦ |s k|) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c θ : ℝ, c ≠ 0 ∧
      TendstoLocallyUniformly
        (fun k z ↦ genA m (z + s (φ k)) * Complex.exp (-((κ * s (φ k) : ℝ) : ℂ)))
        (fun z ↦ (c : ℂ) * Complex.exp ((κ : ℂ) * z) * Complex.sin (Real.pi * (z - θ))) atTop := by
  exact Translate.translate_limit hw hlim hU hs

theorem tendsto_compR (m : ℝ → ℝ) (N : ℕ) :
    Tendsto (fun z : ℂ ↦ (∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ))) /
      (∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))))
      (cocompact ℂ) (𝓝 1) := by
  have := tendsto_finsetProd (Finset.Ioo (-(N : ℤ)) N)
    (fun j _ ↦ Comparable.tendsto_sub_div_sub (compBeta m N j : ℂ)
      ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))
  simpa [Finset.prod_div_distrib] using this

theorem sin_add_I_cos (w : ℂ) :
    Complex.sin w + Complex.I * Complex.cos w = Complex.I * Complex.exp (-(Complex.I * w)) := by
  have : Complex.exp (-(Complex.I * w)) = Complex.cos w - Complex.sin w * Complex.I := by
    rw [show -(Complex.I * w) = (-w) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [this]
  have := Complex.I_mul_I
  linear_combination (Complex.sin w) * this

/-- The translates of `B` along a sequence `|s_k| → ∞` along which the translates of `A`
converge. -/
theorem tendsto_compB_translate (hw : OCS.IsMultWeight m a b) (N : ℕ) {κ : ℝ}
    {s : ℕ → ℝ} (hs : Tendsto (fun k ↦ |s k|) atTop atTop) {Finf : ℂ → ℂ} (hFinf : Continuous Finf)
    (hA : TendstoLocallyUniformly
      (fun k z ↦ genA m (z + s k) * Complex.exp (-((κ * s k : ℝ) : ℂ))) Finf atTop) :
    TendstoLocallyUniformly
      (fun k z ↦ compB m N (z + s k) * Complex.exp (-((κ * s k : ℝ) : ℂ)))
      (fun z ↦ Finf (z - 1 / 2)) atTop := by
  have hA' := hA.comp (fun z : ℂ ↦ z - 1 / 2) (by fun_prop)
  have hR := Limits.tendstoLU_comp_add_real (tendsto_compR m N) hs
  have hcont1 : Continuous (Finf ∘ fun z : ℂ ↦ z - 1 / 2) := hFinf.comp (by fun_prop)
  have hprod := hA'.mul₀ hR hcont1 (continuous_const)
  rw [show (Finf ∘ fun z : ℂ ↦ z - 1 / 2) * (fun _ : ℂ ↦ (1 : ℂ)) = fun z ↦ Finf (z - 1 / 2) by
    funext z; simp] at hprod
  refine Limits.tendstoLU_congr_on_compacts hprod fun K hK ↦ ?_
  obtain ⟨ρ₀, hfar⟩ := exists_far m N
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  filter_upwards [hs.eventually_ge_atTop (r + ρ₀)] with k hk z hz
  have hzn : ρ₀ ≤ ‖z + (s k : ℂ)‖ := by
    have h1 := hr hz
    rw [mem_closedBall, dist_zero_right] at h1
    have h3 : ‖(s k : ℂ)‖ ≤ ‖z + (s k : ℂ)‖ + ‖z‖ := by
      have := norm_sub_le (z + (s k : ℂ)) z
      simpa using this
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    linarith
  obtain ⟨hSig, -⟩ := hfar _ hzn
  set y : ℂ := z + (s k : ℂ) with hy
  have hQ : ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (y - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj h
    have := (hSig j hj).2
    rw [sub_eq_zero.1 h, sub_self, norm_zero] at this
    linarith
  have hBQ := compB_mul_Q hw N y
  have hBeq : compB m N y = genA m (y - 1 / 2) *
      ((∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (y - (compBeta m N j : ℂ))) /
        ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (y - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))) := by
    rw [mul_div_assoc', eq_div_iff hQ]
    exact hBQ
  simp only [Pi.mul_apply, Function.comp]
  rw [hBeq, show y - 1 / 2 = z - 1 / 2 + s k by rw [hy]; ring]
  ring

/-- Translates of `E_κ` converge to `i c e^{-iπ(z - θ)}`. -/
theorem tendsto_compEκ_translate (hw : OCS.IsMultWeight m a b) (N : ℕ) {κ : ℝ}
    {s : ℕ → ℝ} (hs : Tendsto (fun k ↦ |s k|) atTop atTop) {c θ : ℝ}
    (hA : TendstoLocallyUniformly
      (fun k z ↦ genA m (z + s k) * Complex.exp (-((κ * s k : ℝ) : ℂ)))
      (fun z ↦ (c : ℂ) * Complex.exp ((κ : ℂ) * z) * Complex.sin (Real.pi * (z - θ))) atTop) :
    TendstoLocallyUniformly (fun k z ↦ compEκ m κ N (z + s k))
      (fun z ↦ Complex.I * c * Complex.exp (-(Complex.I * (Real.pi * (z - θ))))) atTop := by
  set Finf : ℂ → ℂ := fun z ↦ (c : ℂ) * Complex.exp ((κ : ℂ) * z) * Complex.sin (Real.pi * (z - θ))
    with hFinf
  have hFc : Continuous Finf := by rw [hFinf]; fun_prop
  have hB := tendsto_compB_translate hw N hs hFc hA
  have hBc : Continuous (fun z ↦ Finf (z - 1 / 2)) := hFc.comp (by fun_prop)
  have h1 := Limits.tendstoLU_const_mul (e := fun _ : ℂ ↦ Complex.I * ((Real.exp (κ / 2) : ℝ) : ℂ))
    (by fun_prop) hB hBc
  have h2 := hA.sub h1
  have h3 := Limits.tendstoLU_const_mul (e := fun z : ℂ ↦ Complex.exp (-((κ : ℂ) * z)))
    (by fun_prop) h2 (by
      have : Continuous (Finf - fun z ↦
          Complex.I * ((Real.exp (κ / 2) : ℝ) : ℂ) * Finf (z - 1 / 2)) :=
        hFc.sub (continuous_const.mul hBc)
      exact this)
  refine (h3.congr ?_).congr_right ?_
  · intro k z
    simp only [Pi.sub_apply, compEκ]
    have : Complex.exp (-((κ : ℂ) * (z + s k))) =
        Complex.exp (-((κ : ℂ) * z)) * Complex.exp (-((κ * s k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]
    ring
  · intro z
    simp only [Pi.sub_apply, hFinf]
    have hl : ((Real.exp (κ / 2) : ℝ) : ℂ) = Complex.exp ((κ : ℂ) / 2) := by
      rw [Complex.ofReal_exp]; push_cast; ring_nf
    have e1 : Complex.exp ((κ : ℂ) * (z - 1 / 2)) =
        Complex.exp ((κ : ℂ) * z) * Complex.exp (-((κ : ℂ) / 2)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have e2 : Complex.sin (Real.pi * (z - 1 / 2 - θ)) = -Complex.cos (Real.pi * (z - θ)) := by
      rw [show (Real.pi : ℂ) * (z - 1 / 2 - θ) = Real.pi * (z - θ) - Real.pi / 2 by ring,
        Complex.sin_sub_pi_div_two]
    have e3 : Complex.exp (-((κ : ℂ) * z)) * Complex.exp ((κ : ℂ) * z) = 1 := by
      rw [← Complex.exp_add]; simp
    have e4 : Complex.exp ((κ : ℂ) / 2) * Complex.exp (-((κ : ℂ) / 2)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hl, e1, e2]
    have := sin_add_I_cos ((Real.pi : ℂ) * (z - θ))
    calc _ = (Complex.exp (-((κ : ℂ) * z)) * Complex.exp ((κ : ℂ) * z)) *
            (c * Complex.sin (Real.pi * (z - θ))) +
          (Complex.exp (-((κ : ℂ) * z)) * Complex.exp ((κ : ℂ) * z)) *
            (Complex.exp ((κ : ℂ) / 2) * Complex.exp (-((κ : ℂ) / 2))) *
            (Complex.I * (c * Complex.cos (Real.pi * (z - θ)))) := by ring
      _ = c * (Complex.sin (Real.pi * (z - θ)) + Complex.I * Complex.cos (Real.pi * (z - θ))) := by
          rw [e3, e4]; ring
      _ = _ := by rw [this]; ring

/-- **Local phase rigidity**: for a phase function `φ` of `E_κ = compEκ m κ N`,
`φ(s + τ) - φ(s) - π τ → 0` uniformly in `|τ| ≤ 2` as `|s| → ∞`. -/
theorem phase_rigidity (hw : OCS.IsMultWeight m a b) (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) {κ : ℝ}
    (hU : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C) {N : ℕ}
    {φ : ℝ → ℝ} (hφ : IsPhaseFunction (compEκ m κ N) φ) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ s : ℝ, X ≤ |s| → ∀ τ : ℝ, |τ| ≤ 2 →
      |φ (s + τ) - φ s - Real.pi * τ| ≤ ε := by
  intro ε hε
  by_contra hcon
  push Not at hcon
  choose s hs1 τ hτ1 hτ2 using hcon
  have hs : Tendsto (fun k : ℕ ↦ |s (k : ℝ)|) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ hs1 (k : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨ψ, hψ, c, θ, hc, hT⟩ := genA_translate_limit hw hlim hU hs
  set s' : ℕ → ℝ := fun k ↦ s ((ψ k : ℕ) : ℝ) with hs'
  have hs'' : Tendsto (fun k ↦ |s' k|) atTop atTop := hs.comp hψ.tendsto_atTop
  have hE := tendsto_compEκ_translate hw N hs'' hT
  -- restrict to the real segment `[-2, 2]`
  have hKc : IsCompact (Complex.ofReal '' Icc (-2 : ℝ) 2) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hu := ((tendstoLocallyUniformly_iff_forall_isCompact.1 hE) _ hKc).comp Complex.ofReal
  set w : ℂ := Complex.I * c * Complex.exp (Complex.I * (Real.pi * θ)) with hw0
  have hwne : w ≠ 0 := by
    rw [hw0]
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hc)) (Complex.exp_ne_zero _)
  have hu2 : TendstoUniformlyOn (fun k (x : ℝ) ↦ compEκ m κ N ((s' k : ℝ) + x : ℝ))
      (fun x : ℝ ↦ w * Complex.exp (-(Complex.I * (Real.pi * x)))) atTop (Icc (-2) 2) := by
    have hf : (fun x : ℝ ↦ w * Complex.exp (-(Complex.I * (Real.pi * x)))) =
        ((fun z : ℂ ↦ Complex.I * c * Complex.exp (-(Complex.I * (Real.pi * (z - θ))))) ∘
          Complex.ofReal) := by
      funext x
      simp only [Function.comp, hw0]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    rw [hf]
    refine (hu.mono (fun x hx ↦ ⟨x, hx, rfl⟩)).congr (Eventually.of_forall fun k x _ ↦ ?_)
    simp only [Function.comp]
    push_cast
    rw [add_comm]
  have hphase : ∀ k x, compEκ m κ N (((s' k : ℝ) + x : ℝ) : ℂ) =
      (‖compEκ m κ N (((s' k : ℝ) + x : ℝ) : ℂ)‖ : ℂ) *
        Complex.exp (-(Complex.I * ((φ (s' k + x) : ℝ) : ℂ))) := fun k x ↦ hφ.2 _
  have hdrift := Rigidity.phase_drift_small
    (E := fun k (x : ℝ) ↦ compEκ m κ N (((s' k : ℝ) + x : ℝ) : ℂ))
    (φ := fun k x ↦ φ (s' k + x)) (fun k ↦ hφ.1.comp (continuous_const.add continuous_id))
    hphase hwne hu2 ε hε
  obtain ⟨k, hk⟩ := hdrift.exists
  have := hk (τ ((ψ k : ℕ) : ℝ)) (abs_le.1 (hτ1 _))
  have h2 := hτ2 ((ψ k : ℕ) : ℝ)
  simp only [hs', add_zero] at this
  linarith

/-- A strictly monotone surjection `ℤ → ℤ` is a translation. -/
theorem strictMono_int_surj_eq_add {ν : ℤ → ℤ} (hν : StrictMono ν) (hs : Function.Surjective ν) :
    ∀ j, ν j = j + ν 0 := by
  have hstep : ∀ j, ν (j + 1) = ν j + 1 := by
    intro j
    have h1 : ν j < ν (j + 1) := hν (lt_add_one j)
    by_contra hne
    have h2 : ν j + 1 < ν (j + 1) := by omega
    obtain ⟨i, hi⟩ := hs (ν j + 1)
    have h3 : ν j < ν i := by omega
    have h4 : ν i < ν (j + 1) := by omega
    have := hν.lt_iff_lt.1 h3
    have := hν.lt_iff_lt.1 h4
    omega
  intro j
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hstep, ih]; ring
  | pred i ih =>
    have := hstep (-(i : ℤ) - 1)
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at this
    omega

theorem exists_abs_idx_ge (hw : OCS.IsMultWeight m a b) (J : ℕ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ |x| → (J : ℤ) ≤ |OCS.multIdx m x| := by
  have ha := hw.pos
  refine ⟨(J + 1) / a, fun x hx ↦ ?_⟩
  have hfl := Int.floor_le (OCS.multPrim m x)
  have hfl2 := Int.lt_floor_add_one (OCS.multPrim m x)
  unfold OCS.multIdx
  rcases le_or_gt 0 x with hx0 | hx0
  · have := (OCS.multPrim_sub_bounds hw hx0).1
    rw [OCS.multPrim_zero, sub_zero, sub_zero] at this
    rw [abs_of_nonneg hx0] at hx
    have h1 : ((J : ℝ) + 1) ≤ a * x := by rwa [div_le_iff₀ ha, mul_comm] at hx
    have h2 : (J : ℝ) < ⌊OCS.multPrim m x⌋ := by linarith
    have h3 : (J : ℤ) < ⌊OCS.multPrim m x⌋ := by exact_mod_cast h2
    exact (by omega : (J : ℤ) ≤ ⌊OCS.multPrim m x⌋).trans (le_abs_self _)
  · have := (OCS.multPrim_sub_bounds hw hx0.le).1
    rw [OCS.multPrim_zero, zero_sub] at this
    rw [abs_of_neg hx0] at hx
    have h1 : ((J : ℝ) + 1) ≤ a * (-x) := by rwa [div_le_iff₀ ha, mul_comm] at hx
    have h2 : (⌊OCS.multPrim m x⌋ : ℝ) ≤ -(J : ℝ) := by nlinarith
    have h3 : ⌊OCS.multPrim m x⌋ ≤ -(J : ℤ) := by exact_mod_cast h2
    exact (by omega : (J : ℤ) ≤ -⌊OCS.multPrim m x⌋).trans (neg_le_abs _)

theorem eventually_le_abs_multBary (hw : OCS.IsMultWeight m a b) (B : ℝ) :
    ∀ᶠ j in cofinite, B ≤ |OCS.multBary m j| := by
  have hfin := (OCS.isGenusOneData_multGammaC hw).finite_inter_ball B
  have hinj : Function.Injective fun j : ℤ ↦ ((OCS.multBary m j : ℝ) : ℂ) :=
    OCS.injective_multBaryC hw
  have := hfin.preimage (f := fun j : ℤ ↦ ((OCS.multBary m j : ℝ) : ℂ)) hinj.injOn
  rw [eventually_cofinite]
  refine this.subset fun j hj ↦ ?_
  simp only [mem_ofPred_eq, not_le] at hj
  refine ⟨⟨_, ⟨j, rfl⟩, rfl⟩, ?_⟩
  simpa [mem_ball_zero_iff] using hj

/-- A continuous strictly increasing `φ` that increases by at least `π/2` per unit step far out
(`|s| ≥ X₀`, `0 ≤ X₀`) is onto. -/
private lemma surj_of_step {φ : ℝ → ℝ} (hmono : StrictMono φ) (hcont : Continuous φ) {X₀ : ℝ}
    (hX₀0 : 0 ≤ X₀) (hstep : ∀ s : ℝ, X₀ ≤ |s| → Real.pi / 2 ≤ φ (s + 1) - φ s) :
    Function.Surjective φ := by
  have hupn : ∀ n : ℕ, φ X₀ + n * (Real.pi / 2) ≤ φ (X₀ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h := hstep (X₀ + k) (by
        rw [abs_of_nonneg (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      push_cast
      rw [show X₀ + ((k : ℝ) + 1) = X₀ + k + 1 by ring]
      linarith
  have hdownn : ∀ n : ℕ, φ (-X₀ - n) ≤ φ (-X₀) - n * (Real.pi / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h := hstep (-X₀ - ((k : ℝ) + 1)) (by
        rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      push_cast
      rw [show -X₀ - ((k : ℝ) + 1) + 1 = -X₀ - k by ring] at h
      linarith
  refine hcont.surjective ?_ ?_
  · refine tendsto_atTop_atTop_of_monotone hmono.monotone fun B ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((B - φ X₀) / (Real.pi / 2))
    refine ⟨X₀ + n, ?_⟩
    have := hupn n
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  · refine tendsto_atBot_atBot_of_monotone hmono.monotone fun B ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ (-X₀) - B) / (Real.pi / 2))
    refine ⟨-X₀ - n, ?_⟩
    have := hdownn n
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith

/-- The zeros of `A` on the real axis are exactly the points where the phase of `E` is in
`π/2 + π ℤ`. -/
private lemma phase_levels_iff (hw : OCS.IsMultWeight m a b) {κ : ℝ} {N : ℕ}
    (h0 : ∀ x : ℝ, compEκ m κ N (x : ℂ) ≠ 0) {φ : ℝ → ℝ}
    (hφ : IsPhaseFunction (compEκ m κ N) φ) (x : ℝ) :
    genA m (x : ℂ) = 0 ↔ ∃ n : ℤ, φ x = Real.pi / 2 + Real.pi * n := by
  have hre := IsPhaseFunction.re_eq hφ x
  rw [compEκ_re hw] at hre
  have hn : 0 < ‖compEκ m κ N (x : ℂ)‖ := norm_pos_iff.2 (h0 x)
  have hexp := Real.exp_pos (-(κ * x))
  have hAre : genA m (x : ℂ) = 0 ↔ (genA m (x : ℂ)).re = 0 := by
    constructor
    · intro h; rw [h]; simp
    · intro h
      exact Complex.ext (by rw [h, Complex.zero_re]) (by rw [genA_real hw x, Complex.zero_im])
  rw [hAre]
  have : (genA m (x : ℂ)).re = 0 ↔ Real.cos (φ x) = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at hre
      exact (mul_eq_zero.1 hre.symm).resolve_left hn.ne'
    · intro h
      rw [h, mul_zero] at hre
      exact (mul_eq_zero.1 hre).resolve_left hexp.ne'
  rw [this, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [hn]; ring⟩

/-- The phase function of `E` is strictly increasing and takes the values `π/2 + π ℤ` exactly on
`Γ`: `φ(γ_j) = π/2 + π (j + k₀)` for a fixed integer `k₀`. -/
theorem phase_levels (hw : OCS.IsMultWeight m a b) (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) {κ : ℝ}
    (hU : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j)
    {φ : ℝ → ℝ} (hφ : IsPhaseFunction (compEκ m κ N) φ) :
    StrictMono φ ∧ ∃ k₀ : ℤ, ∀ j : ℤ, φ (OCS.multBary m j) = Real.pi / 2 + Real.pi * (j + k₀) := by
  have h0 := compEκ_ne_zero_real hw hN κ
  have hstrict := isStrictHB_compEκ hw hN κ
  have hmono : StrictMono φ := IsPhaseFunction.strictMono_of_isStrictHB hstrict h0 hφ
  refine ⟨hmono, ?_⟩
  -- the levels of the phase
  have hlev := phase_levels_iff hw h0 hφ
  -- `φ` is onto
  have hrig := phase_rigidity hw hlim hU hφ (Real.pi / 2) (by positivity)
  obtain ⟨X, hX⟩ := hrig
  have hstep : ∀ s : ℝ, X ≤ |s| → Real.pi / 2 ≤ φ (s + 1) - φ s := fun s hs ↦ by
    have := hX s hs 1 (by simp)
    rw [abs_le] at this
    linarith [this.1]
  have hsurj : Function.Surjective φ :=
    surj_of_step hmono hφ.1 (le_max_right X 0) fun s hs ↦ hstep s ((le_max_left _ _).trans hs)
  -- the integers attached to the points of `Γ`
  have hex : ∀ j : ℤ, ∃ n : ℤ, φ (OCS.multBary m j) = Real.pi / 2 + Real.pi * n := fun j ↦
    (hlev _).1 ((genA_eq_zero_iff hw _).2 ⟨j, rfl⟩)
  choose ν hν using hex
  have hνmono : StrictMono ν := by
    intro j k hjk
    have h1 := hmono (OCS.strictMono_multBary hw hjk)
    rw [hν j, hν k] at h1
    have : (ν j : ℝ) < ν k := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hνsurj : Function.Surjective ν := by
    intro n
    obtain ⟨x, hx⟩ := hsurj (Real.pi / 2 + Real.pi * n)
    obtain ⟨j, hj⟩ := (genA_eq_zero_iff hw (x : ℂ)).1 ((hlev x).2 ⟨n, hx⟩)
    have hxj : x = OCS.multBary m j := by exact_mod_cast hj
    refine ⟨j, ?_⟩
    have := hν j
    rw [← hxj, hx] at this
    have : (n : ℝ) = ν j := by nlinarith [Real.pi_pos]
    exact_mod_cast this.symm
  have hlin := strictMono_int_surj_eq_add hνmono hνsurj
  refine ⟨ν 0, fun j ↦ ?_⟩
  rw [hν j, hlin j]
  push_cast
  ring

theorem phase_asymptotics (hw : OCS.IsMultWeight m a b) (hlim : Tendsto m (cocompact ℝ) (𝓝 1))
    {κ : ℝ}
    (hU : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C) {N : ℕ}
    {φ : ℝ → ℝ} (hφ : IsPhaseFunction (compEκ m κ N) φ) {k₀ : ℤ}
    (hk₀ : ∀ j : ℤ, φ (OCS.multBary m j) = Real.pi / 2 + Real.pi * (j + k₀)) :
    Tendsto (fun x : ℝ ↦ φ x - Real.pi * OCS.multPrim m x) (cocompact ℝ)
      (𝓝 (Real.pi * k₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpi := Real.pi_pos
  obtain ⟨X₁, hX₁⟩ := phase_rigidity hw hlim hU hφ (ε / 4) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Gaps.tendsto_multPrim_sub hw hlim 2 (ε / (4 * Real.pi)) (by positivity)
  have hev3 : ∀ᶠ j in cofinite, |OCS.multPrim m (OCS.multBary m j) - (j + 1 / 2)| <
      ε / (4 * Real.pi) := by
    have := (Gaps.tendsto_multPrim_multBary hw hlim).eventually
      (Metric.ball_mem_nhds 0 (show 0 < ε / (4 * Real.pi) by positivity))
    filter_upwards [this] with j hj
    simpa [Real.dist_eq] using hj
  have hev4 : ∀ᶠ j in cofinite, OCS.multPt m (j + 1) - OCS.multPt m j < 2 :=
    (Gaps.tendsto_multPt_succ_sub hw hlim).eventually (gt_mem_nhds (by norm_num))
  have hev5 := eventually_le_abs_multBary hw (max X₁ X₂)
  obtain ⟨J, hJ⟩ := Gaps.exists_index_of_cofinite (hev3.and (hev4.and hev5))
  obtain ⟨X, hX⟩ := exists_abs_idx_ge hw J
  have hXev : ∀ᶠ x : ℝ in cocompact ℝ, X ≤ |x| := by
    refine mem_cocompact.2 ⟨Icc (-X) X, isCompact_Icc, fun x hx ↦ ?_⟩
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rw [mem_ofPred_eq]
    rcases hx with h | h
    · exact (lt_neg.1 h).le.trans (neg_le_abs x)
    · exact h.le.trans (le_abs_self x)
  filter_upwards [hXev] with x hx
  set j := OCS.multIdx m x
  have hjJ : (J : ℤ) ≤ |j| := hX x hx
  obtain ⟨h3, h4, h5⟩ := hJ j hjJ
  set s := OCS.multBary m j with hs
  obtain ⟨hm1, hm2⟩ := OCS.multIdx_mem hw x
  obtain ⟨hb1, hb2⟩ := OCS.multBary_mem hw j
  have hapos : 0 < a / (2 * b ^ 2) := by have := hw.b_pos; have := hw.pos; positivity
  have hτ : |x - s| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hs1 : X₁ ≤ |s| := (le_max_left _ _).trans h5
  have hs2 : X₂ ≤ |s| := (le_max_right _ _).trans h5
  have e1 := hX₁ s hs1 (x - s) hτ
  have e2 := hX₂ s hs2 (x - s) hτ
  rw [add_sub_cancel] at e1 e2
  have e3 := hk₀ j
  rw [Real.dist_eq]
  have : φ x - Real.pi * OCS.multPrim m x - Real.pi * k₀ =
      (φ x - φ s - Real.pi * (x - s)) - Real.pi * (OCS.multPrim m x - OCS.multPrim m s - (x - s)) -
        Real.pi * (OCS.multPrim m s - (j + 1 / 2)) := by
    rw [hs, e3]; ring
  rw [this]
  have t1 : Real.pi * |OCS.multPrim m x - OCS.multPrim m s - (x - s)| ≤ ε / 4 := by
    calc _ ≤ Real.pi * (ε / (4 * Real.pi)) := by gcongr
      _ = ε / 4 := by field_simp
  have t2 : Real.pi * |OCS.multPrim m s - (j + 1 / 2)| ≤ ε / 4 := by
    calc _ ≤ Real.pi * (ε / (4 * Real.pi)) := by gcongr
      _ = ε / 4 := by field_simp
  calc |(φ x - φ s - Real.pi * (x - s)) -
          Real.pi * (OCS.multPrim m x - OCS.multPrim m s - (x - s)) -
        Real.pi * (OCS.multPrim m s - (j + 1 / 2))|
      ≤ |φ x - φ s - Real.pi * (x - s)| +
        |Real.pi * (OCS.multPrim m x - OCS.multPrim m s - (x - s))| +
        |Real.pi * (OCS.multPrim m s - (j + 1 / 2))| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
    _ < ε := by
        rw [abs_mul, abs_mul, abs_of_pos hpi] at *
        linarith

theorem pair_bounds {X Y Z W mΓ mB m₀ a₁ a₂ b₁ b₂ : ℝ} (hW : 0 < W) (ha₁ : 0 < a₁)
    (hb₁ : 0 < b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hm₀ : 0 < m₀) (hmax : m₀ ≤ max mΓ mB)
    (hmΓ : 0 ≤ mΓ) (hmB : 0 ≤ mB) (hmΓ1 : mΓ ≤ 1) (hmB1 : mB ≤ 1)
    (hX : a₁ * W * mΓ ≤ X ∧ X ≤ a₂ * W * mΓ) (hY : b₁ * W * mB ≤ Y ∧ Y ≤ b₂ * W * mB)
    (hZ0 : 0 ≤ Z) (hZ : X ^ 2 + Y ^ 2 ≤ Z ^ 2) (hZ' : Z ≤ X + Y) :
    min a₁ b₁ * m₀ * W ≤ Z ∧ Z ≤ (a₂ + b₂) * W := by
  constructor
  · set κ := min a₁ b₁
    have hXl : κ * W * mΓ ≤ X := le_trans (by gcongr; exact min_le_left _ _) hX.1
    have hYl : κ * W * mB ≤ Y := le_trans (by gcongr; exact min_le_right _ _) hY.1
    have hk : 0 ≤ κ * W := by positivity
    have hX0 : 0 ≤ X := le_trans (by positivity) hXl
    have hY0 : 0 ≤ Y := le_trans (by positivity) hYl
    have hZm : (κ * m₀ * W) ^ 2 ≤ Z ^ 2 := by
      rcases le_max_iff.1 hmax with h | h
      · have : κ * W * m₀ ≤ X := le_trans (mul_le_mul_of_nonneg_left h hk) hXl
        nlinarith [sq_nonneg Y, mul_nonneg hk hm₀.le]
      · have : κ * W * m₀ ≤ Y := le_trans (mul_le_mul_of_nonneg_left h hk) hYl
        nlinarith [sq_nonneg X, mul_nonneg hk hm₀.le]
    exact (pow_le_pow_iff_left₀ (by positivity) hZ0 (by norm_num)).1 hZm
  · calc Z ≤ X + Y := hZ'
      _ ≤ a₂ * W * mΓ + b₂ * W * mB := add_le_add hX.2 hY.2
      _ ≤ a₂ * W * 1 + b₂ * W * 1 := by gcongr
      _ = (a₂ + b₂) * W := by ring

theorem exists_max_ge (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN34 : ∀ j : ℤ, N ≤ |j| → 3 / 4 < OCS.multBary m (j + 1) - OCS.multBary m j) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z : ℂ, m₀ ≤ max (min 1 (infDist z (OCS.multGammaC m)))
      (min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)))) := by
  obtain ⟨η, hη, hηd⟩ := exists_eta hw hN34
  have hΓne : (OCS.multGammaC m).Nonempty := ⟨_, ⟨_, ⟨0, rfl⟩, rfl⟩⟩
  have hΓBne : (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  refine ⟨min 1 (η / 2), lt_min one_pos (by positivity), fun z ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have h1 : min 1 (infDist z (OCS.multGammaC m)) < min 1 (η / 2) :=
    lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) < min 1 (η / 2) :=
    lt_of_le_of_lt (le_max_right _ _) hlt
  have hd1 : infDist z (OCS.multGammaC m) < η / 2 := by
    by_contra hh; push Not at hh
    have : min (1 : ℝ) (η / 2) ≤ min 1 (infDist z (OCS.multGammaC m)) := min_le_min le_rfl hh
    linarith
  have hd2 : infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)) < η / 2 := by
    by_contra hh; push Not at hh
    have : min (1 : ℝ) (η / 2) ≤
        min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ))) :=
      min_le_min le_rfl hh
    linarith
  have := Comparable.le_infDist_add_infDist hΓne hΓBne hηd z
  linarith

/-- `|A|² λ² |B|²` bounds for `A - i λ B` on `Im z ≥ 0`. -/
theorem norm_sq_bounds_lam (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {lam : ℝ}
    (hlam : 0 < lam) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖genA m z‖ ^ 2 + (lam * ‖compB m N z‖) ^ 2 ≤
        ‖genA m z - Complex.I * lam * compB m N z‖ ^ 2 ∧
      ‖genA m z - Complex.I * lam * compB m N z‖ ≤ ‖genA m z‖ + lam * ‖compB m N z‖ := by
  have hE := isHB_genA_sub_lam_compB hw hN hlam
  set E' : ℂ → ℂ := fun z ↦ genA m z - Complex.I * lam * compB m N z with hE'
  have hfs : fstar E' z = genA m z + Complex.I * lam * compB m N z := by
    simp only [hE', fstar, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [genA_conj hw, compB_conj hw, Complex.conj_conj, Complex.conj_conj]
    ring
  have hstar : ‖fstar E' z‖ ≤ ‖E' z‖ := by
    rcases hz.eq_or_lt with h | h
    · rw [norm_fstar]
      have : conj z = z := Complex.conj_eq_iff_im.2 h.symm
      rw [this]
    · exact hE.norm_fstar_le h
  have hpar := parallelogram_law_with_norm ℂ (genA m z) (Complex.I * lam * compB m N z)
  have h1 : ‖Complex.I * lam * compB m N z‖ = lam * ‖compB m N z‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
      one_mul]
  rw [h1] at hpar
  have e1 : genA m z + Complex.I * lam * compB m N z = fstar E' z := hfs.symm
  have e2 : genA m z - Complex.I * lam * compB m N z = E' z := rfl
  rw [e1, e2] at hpar
  have hs2 : ‖fstar E' z‖ ^ 2 ≤ ‖E' z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstar 2
  refine ⟨by nlinarith [sq_nonneg ‖fstar E' z‖], ?_⟩
  show ‖genA m z - Complex.I * lam * compB m N z‖ ≤ _
  calc _ ≤ ‖genA m z‖ + ‖Complex.I * lam * compB m N z‖ := norm_sub_le _ _
    _ = _ := by rw [h1]

/-- **The phase construction with phase asymptotics** (generalised at assembly to a linear drift
`κ`).  If `U = π Im z + κ Re z + O(1)` on `Im z ≥ 0` (`κ ≠ 0` is the generic case, e.g. for the
example of p. 798), take `E = compEκ m κ N = e^{-κ z}(A - i e^{κ/2} B)` (the factor `e^{κ/2}`
compensates the amplitude ratio `e^{-κ/2}` of `A` and `B = A(· - 1/2) P/Q`; the plain twist
`e^{-κ z}(A - iB)` has the right modulus but not the right phase).  `E_κ + E_κ^* = 2 e^{-κ z} A` has
zero set `Γ`, `|E_κ| ≃ e^{π Im z}`, `E_κ ∈ \overline{HB}`, and the phase `φ` (with
`φ' = phaseDeriv E`, needed for the separation step of Corollary 2) satisfies `φ - π M → c₀`.  The
proof runs through the translates `e^{-κ s} A(· + s) → c e^{κ z} sin π(z - θ)`
(`genA_translate_limit`) and `E_κ(x + s) → i c e^{-iπ(x - θ)}`-type limits (`phase_rigidity`). -/
theorem exists_hb_of_density_phase (hm : Measurable m) (ha : 0 < a) (hlow : ∀ t, a ≤ m t)
    (hup : ∀ t, m t ≤ b) (hlim : Tendsto m (cocompact ℝ) (𝓝 1))
    (hU : ∃ κ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C) :
    ∃ E : ℂ → ℂ, IsHB E ∧ (∀ x : ℝ, E x ≠ 0) ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ z : ℂ, 0 ≤ z.im →
        c * Real.exp (Real.pi * z.im) ≤ ‖E z‖ ∧ ‖E z‖ ≤ C * Real.exp (Real.pi * z.im)) ∧
      (∀ z : ℂ, E z + fstar E z = 0 ↔ ∃ γ ∈ OCS.multGamma m, z = (γ : ℂ)) ∧
      ∃ φ : ℝ → ℝ, IsPhaseFunction E φ ∧ (∀ x : ℝ, HasDerivAt φ (phaseDeriv E x) x) ∧
        StrictMono φ ∧ ∃ c₀ : ℝ,
        Tendsto (fun x ↦ φ x - Real.pi * OCS.multPrim m x) (cocompact ℝ) (𝓝 c₀) := by
  obtain ⟨κ, C, hUκ⟩ := hU
  have hw : OCS.IsMultWeight m a b := ⟨hm, ha, hlow, hup⟩
  obtain ⟨N, hN34⟩ := Gaps.exists_gap_index_strong hw hlim
  have hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j :=
    fun j hj ↦ by linarith [hN34 j hj]
  have hE := isHB_compEκ hw hN κ
  have h0 := compEκ_ne_zero_real hw hN κ
  have hUC : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im →
      |OCS.multU m 0 z - Real.pi * z.im - κ * z.re| ≤ C := ⟨C, hUκ⟩
  obtain ⟨φ, hφ, hφd⟩ := exists_isPhaseFunction hE.1 h0
  obtain ⟨hmono, k₀, hk₀⟩ := phase_levels hw hlim hUC hN hφ
  refine ⟨compEκ m κ N, hE, h0, ?_, ?_, φ, hφ, hφd, hmono, Real.pi * k₀,
    phase_asymptotics hw hlim hUC hφ hk₀⟩
  · -- bounds `|E_κ| ≃ e^{π Im z}`
    obtain ⟨m₀, hm₀, hmax⟩ := exists_max_ge hw hN34
    obtain ⟨cA₁, cA₂, hcA₁, hcA₂, hcA⟩ := norm_genA_comparable_of_hU hw hUC
    obtain ⟨cB₁, cB₂, hcB₁, hcB₂, hcB⟩ := norm_compB_comparable hw hN
    set lam := Real.exp (κ / 2) with hlam
    have hlam0 : 0 < lam := Real.exp_pos _
    refine ⟨min cA₁ (cB₁ * Real.exp (-C)) * m₀, cA₂ + cB₂ * Real.exp C,
      by have := hcB₁; have := hcA₁; positivity, fun z hz ↦ ?_⟩
    have hy : |z.im| = z.im := abs_of_nonneg hz
    obtain ⟨hA1, hA2⟩ := hcA z
    obtain ⟨hB1, hB2⟩ := hcB z hz
    rw [hy] at hA1 hA2
    have hU1 := abs_le.1 (hUκ (z - 1 / 2) (by simpa using hz))
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im] at hU1
    set W := Real.exp (Real.pi * z.im + κ * z.re) with hWdef
    have hW : 0 < W := Real.exp_pos _
    set U1 := OCS.multU m 0 (z - 1 / 2)
    have e1 : Real.exp U1 ≤ Real.exp C * Real.exp (Real.pi * z.im + κ * (z.re - 1 / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (-C) * Real.exp (Real.pi * z.im + κ * (z.re - 1 / 2)) ≤ Real.exp U1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hlW : lam * Real.exp (Real.pi * z.im + κ * (z.re - 1 / 2)) = W := by
      rw [hlam, hWdef, ← Real.exp_add]; congr 1; ring
    set mΓ := min 1 (infDist z (OCS.multGammaC m))
    set mB := min 1 (infDist z (Set.range fun j : ℤ ↦ ((compBeta m N j : ℝ) : ℂ)))
    have hmΓ0 : 0 ≤ mΓ := le_min zero_le_one infDist_nonneg
    have hmB0 : 0 ≤ mB := le_min zero_le_one infDist_nonneg
    obtain ⟨hZ1, hZ2⟩ := norm_sq_bounds_lam hw hN hlam0 hz
    have hpb := pair_bounds (X := ‖genA m z‖) (Y := lam * ‖compB m N z‖)
      (Z := ‖genA m z - Complex.I * lam * compB m N z‖) (W := W) (mΓ := mΓ) (mB := mB)
      (m₀ := m₀) (a₁ := cA₁) (a₂ := cA₂) (b₁ := cB₁ * Real.exp (-C)) (b₂ := cB₂ * Real.exp C)
      hW hcA₁ (by positivity) hcA₂.le (by positivity) hm₀ (hmax z) hmΓ0 hmB0 (min_le_left _ _)
      (min_le_left _ _) ⟨hA1, hA2⟩ ⟨?_, ?_⟩ (norm_nonneg _) hZ1 hZ2
    · -- the norm of `E_κ`
      have hnorm : ‖compEκ m κ N z‖ = Real.exp (-(κ * z.re)) *
          ‖genA m z - Complex.I * lam * compB m N z‖ := by
        unfold compEκ
        rw [norm_mul, Complex.norm_exp]
        congr 2
        simp
      have hexp : Real.exp (-(κ * z.re)) * W = Real.exp (Real.pi * z.im) := by
        rw [hWdef, ← Real.exp_add]; congr 1; ring
      have hexp0 : 0 < Real.exp (-(κ * z.re)) := Real.exp_pos _
      rw [hnorm]
      obtain ⟨hl, hu⟩ := hpb
      constructor
      · calc min cA₁ (cB₁ * Real.exp (-C)) * m₀ * Real.exp (Real.pi * z.im)
            = Real.exp (-(κ * z.re)) * (min cA₁ (cB₁ * Real.exp (-C)) * m₀ * W) := by
              rw [← hexp]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl hexp0.le
      · calc Real.exp (-(κ * z.re)) * ‖genA m z - Complex.I * lam * compB m N z‖
            ≤ Real.exp (-(κ * z.re)) * ((cA₂ + cB₂ * Real.exp C) * W) :=
              mul_le_mul_of_nonneg_left hu hexp0.le
          _ = (cA₂ + cB₂ * Real.exp C) * Real.exp (Real.pi * z.im) := by rw [← hexp]; ring
    · calc cB₁ * Real.exp (-C) * W * mB = cB₁ * (lam * (Real.exp (-C) *
            Real.exp (Real.pi * z.im + κ * (z.re - 1 / 2)))) * mB := by rw [← hlW]; ring
        _ ≤ cB₁ * (lam * Real.exp U1) * mB := by gcongr
        _ = lam * (cB₁ * Real.exp U1 * mB) := by ring
        _ ≤ lam * ‖compB m N z‖ := by gcongr
    · calc lam * ‖compB m N z‖ ≤ lam * (cB₂ * Real.exp U1 * mB) := by gcongr
        _ ≤ lam * (cB₂ * (Real.exp C * Real.exp (Real.pi * z.im + κ * (z.re - 1 / 2))) * mB) := by
            gcongr
        _ = cB₂ * Real.exp C * W * mB := by rw [← hlW]; ring
  · intro z
    rw [show compEκ m κ N z + fstar (compEκ m κ N) z = 2 * Complex.exp (-((κ : ℂ) * z)) *
      genA m z from compEκ_add_fstar hw κ N z]
    simp only [mul_eq_zero, two_ne_zero, Complex.exp_ne_zero, false_or, genA_eq_zero_iff hw]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨_, ⟨j, rfl⟩, hj⟩
    · rintro ⟨γ, ⟨j, rfl⟩, hj⟩; exact ⟨j, hj⟩

end Phase

end FF
