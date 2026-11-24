/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
import FourierFrames.HB.Phase
import OrtegaCerdaSeip.Lemma3.Main
import FourierFrames.Construction.Gaps
import FourierFrames.Construction.Comparable
import FourierFrames.Construction.PolyHB
import FourierFrames.Construction.Limits
import FourierFrames.Construction.Rigidity

/-!
# The companion `B` of `A` (aux file for `Construction.lean`, M07 §2)

Division by finitely many simple zeros, the companion `B` obtained from `A(z - 1/2)` by moving
finitely many zeros so that the zeros of `A` and `B` interlace, and their basic properties.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace FF

/-! ## A real exponential factor preserves `\overline{HB}` -/

/-- `z ↦ e^{β + c z}` (`c` real) is in `\overline{HB}`: `|e^{β + c z̄}| = |e^{β + c z}|`. -/
theorem isHB_cexp_real_linear (β : ℂ) (c : ℝ) :
    IsHB (fun z : ℂ ↦ Complex.exp (β + c * z)) := by
  refine ⟨by fun_prop, fun z _ ↦ Complex.exp_ne_zero _, fun z _ ↦ le_of_eq ?_⟩
  simp only [Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  simp

/-! ## Gaps of `Γ` and the position of `γ_j` inside `I_j` -/

section Gaps

variable {m : ℝ → ℝ} {a b : ℝ}

/-- If `m → 1` then `|I_j| → 1`, `γ_j - x_j → 1/2` and hence `γ_{j+1} - γ_j → 1` as `|j| → ∞`. -/
theorem tendsto_multBary_sub_multPt (hw : OCS.IsMultWeight m a b)
    (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) :
    Tendsto (fun j : ℤ ↦ OCS.multBary m j - OCS.multPt m j) cofinite (𝓝 (1 / 2)) :=
    Gaps.tendsto_multBary_sub_multPt hw hlim

theorem tendsto_multBary_succ_sub (hw : OCS.IsMultWeight m a b)
    (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) :
    Tendsto (fun j : ℤ ↦ OCS.multBary m (j + 1) - OCS.multBary m j) cofinite (𝓝 1) :=
    Gaps.tendsto_multBary_succ_sub hw hlim

/-- `M(γ_j) = j + 1/2 + o(1)`. -/
theorem tendsto_multPrim_multBary (hw : OCS.IsMultWeight m a b)
    (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) :
    Tendsto (fun j : ℤ ↦ OCS.multPrim m (OCS.multBary m j) - (j + 1 / 2)) cofinite (𝓝 0) :=
    Gaps.tendsto_multPrim_multBary hw hlim

/-- `M(x + τ) - M(x) → τ` uniformly in `|τ| ≤ T` as `|x| → ∞`. -/
theorem tendsto_multPrim_sub (hw : OCS.IsMultWeight m a b)
    (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) (T : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ |x| → ∀ τ : ℝ, |τ| ≤ T →
      |OCS.multPrim m (x + τ) - OCS.multPrim m x - τ| ≤ ε := Gaps.tendsto_multPrim_sub hw hlim T

/-- There is `N` such that `γ_{j+1} - γ_j > 1/2` for `|j| ≥ N`, i.e.
`γ_j + 1/2 ∈ (γ_j, γ_{j+1})`. -/
theorem exists_gap_index (hw : OCS.IsMultWeight m a b) (hlim : Tendsto m (cocompact ℝ) (𝓝 1)) :
    ∃ N : ℕ, ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j :=
    Gaps.exists_gap_index hw hlim

end Gaps

/-! ## Division by finitely many simple zeros -/

/-- `∏_{t ∈ l} (z - t)`. -/
def prodLin (l : List ℂ) (z : ℂ) : ℂ :=
  (l.map fun t ↦ z - t).prod

/-- `F(z) / ∏_{t ∈ l} (z - t)` for an entire `F` vanishing at the distinct points of `l`,
by iterating `dslope`. -/
def divZeros : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], F => F
  | a :: l, F => divZeros l (dslope F a)

/-- `divZeros l F` is entire. -/
theorem differentiable_divZeros (l : List ℂ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (divZeros l F) := by
  induction l generalizing F with
  | nil => exact hF
  | cons a _ ih =>
    refine ih ?_
    intro z
    have h := (differentiableOn_dslope (s := (Set.univ : Set ℂ)) (c := a) (f := F)
      Filter.univ_mem).2 hF.differentiableOn
    exact (h z (Set.mem_univ z)).differentiableAt Filter.univ_mem

/-- `(divZeros l F) z * ∏ (z - t) = F z` if `l` has no repetitions and `F` vanishes on `l`. -/
theorem divZeros_mul_prodLin {l : List ℂ} (hl : l.Nodup) {F : ℂ → ℂ} (hF : ∀ t ∈ l, F t = 0)
    (z : ℂ) : divZeros l F z * prodLin l z = F z := by
  induction l generalizing F with
  | nil => simp [divZeros, prodLin]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha : F a = 0 := hF a (List.mem_cons_self ..)
    have h1 : ∀ t ∈ l, dslope F a t = 0 := by
      intro t ht
      have hta : t ≠ a := fun h ↦ hl.1 (h ▸ ht)
      rw [dslope_of_ne F hta, slope_def_field, hF t (List.mem_cons_of_mem _ ht), ha]
      simp
    have e := ih hl.2 h1
    have h2 := sub_smul_dslope F a z
    rw [ha, sub_zero, smul_eq_mul] at h2
    simp only [divZeros, prodLin, List.map_cons, List.prod_cons] at e ⊢
    rw [← h2, ← e]
    ring

/-- `divZeros` commutes with complex conjugation of real-symmetric data
(`F^* = F`, all `t ∈ l` real). -/
theorem divZeros_conj {l : List ℂ} (hl : ∀ t ∈ l, t.im = 0) {F : ℂ → ℂ}
    (hF : ∀ z, F (conj z) = conj (F z)) (z : ℂ) :
    divZeros l F (conj z) = conj (divZeros l F z) := by
  induction l generalizing F z with
  | nil => exact hF z
  | cons a l ih =>
    have ha : a.im = 0 := hl a (List.mem_cons_self ..)
    have hconja : conj a = a := Complex.conj_eq_iff_im.2 ha
    refine ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)) (fun w ↦ ?_) z
    by_cases hw : w = a
    · subst hw
      rw [hconja, dslope_same]
      have h1 : fstar F = F := by funext u; simp [fstar, hF u]
      have := deriv_fstar F w
      rw [h1, hconja] at this
      exact this
    · have hw' : conj w ≠ a := fun h ↦ hw (by rw [← hconja, ← h]; simp)
      rw [dslope_of_ne F hw', dslope_of_ne F hw, slope_def_field, slope_def_field,
        hF w]
      have haF : conj (F a) = F a := by
        have := hF a
        rw [hconja] at this
        exact this.symm
      simp only [map_div₀, map_sub, hconja, haF]

/-! ## The companion `B` -/

section Companion

variable (m : ℝ → ℝ)

/-- The generating function `A = OCS.multF m 0` of `Γ = {γ_j}`. -/
abbrev genA (z : ℂ) : ℂ := OCS.multF m 0 z

/-- The prescribed zeros `β_j` of `B`: `γ_j + 1/2` for `|j| ≥ N`, the midpoint of `(γ_j, γ_{j+1})`
for `|j| < N`. -/
def compBeta (N : ℕ) (j : ℤ) : ℝ :=
  if |j| < N then (OCS.multBary m j + OCS.multBary m (j + 1)) / 2 else OCS.multBary m j + 1 / 2

/-- The zeros `γ_j + 1/2`, `|j| < N`, of `A(z - 1/2)` that are removed. -/
def compRemoved (N : ℕ) : List ℂ :=
  ((Finset.Ioo (-(N : ℤ)) N).toList).map fun j ↦ ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)

/-- The companion `B(z) = A(z - 1/2) P(z) / Q(z)` with
`P(z) = ∏_{|j|<N} (z - β_j)` and `Q(z) = ∏_{|j|<N} (z - γ_j - 1/2)`. -/
def compB (N : ℕ) (z : ℂ) : ℂ :=
  divZeros (compRemoved m N) (fun w ↦ genA m (w - 1 / 2)) z *
    ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ))

/-- `E = A - i B`. -/
def compE (N : ℕ) (z : ℂ) : ℂ :=
  genA m z - Complex.I * compB m N z

/-- The drift-normalised `E_κ = e^{-κ z}(A - i e^{κ/2} B) = A_κ - i B_κ` with `A_κ = e^{-κ z} A`,
`B_κ = A_κ(· - 1/2) P/Q`.  (`e^{-κ z} E` alone is *not* right for the phase when `κ ≠ 0`: `A` and
`B = A(· - 1/2) P/Q` have amplitude ratio `e^{-κ/2}`, so the phase of `e^{-κ z}(A - iB)` does not
satisfy `φ - π M → c₀`.) -/
def compEκ (κ : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((κ : ℂ) * z)) * (genA m z - Complex.I * Real.exp (κ / 2) * compB m N z)

end Companion

section CompanionLemmas

variable {m : ℝ → ℝ} {a b : ℝ}

/-! ### Basic facts about `A` -/

theorem differentiable_genA (hw : OCS.IsMultWeight m a b) : Differentiable ℂ (genA m) :=
  OCS.differentiable_multF hw 0

theorem genA_conj (hw : OCS.IsMultWeight m a b) (z : ℂ) : genA m (conj z) = conj (genA m z) :=
  OCS.multF_conj hw 0 z

theorem genA_eq_zero_iff (hw : OCS.IsMultWeight m a b) (z : ℂ) :
    genA m z = 0 ↔ ∃ j : ℤ, z = (OCS.multBary m j : ℂ) := by
  rw [genA, OCS.multF_eq_zero_iff hw]
  constructor
  · rintro ⟨γ, ⟨j, rfl⟩, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, h⟩; exact ⟨_, ⟨j, rfl⟩, h⟩

/-- The zeros of `A` are simple. -/
theorem genA_simple (hw : OCS.IsMultWeight m a b) {t : ℂ} (ht : genA m t = 0) :
    deriv (genA m) t ≠ 0 := by
  have hZ : t ∈ OCS.multGammaC m := by
    obtain ⟨j, rfl⟩ := (genA_eq_zero_iff hw t).1 ht
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  have hd := OCS.isGenusOneData_multGammaC hw
  have hP : OCS.canonicalProd (OCS.multGammaC m) (fun w ↦ w⁻¹) t = 0 :=
    (OCS.canonicalProd_eq_zero_iff hd).2 hZ
  have hP' := OCS.deriv_canonicalProd_ne_zero hd hZ
  have hdP : DifferentiableAt ℂ (OCS.canonicalProd (OCS.multGammaC m) (fun w ↦ w⁻¹)) t :=
    (OCS.differentiable_canonicalProd hd) t
  have hE : DifferentiableAt ℂ
      (fun z : ℂ ↦ Complex.exp (-(OCS.multKappa m : ℂ) * z + OCS.multBeta m 0)) t := by fun_prop
  have : genA m = fun z ↦ Complex.exp (-(OCS.multKappa m : ℂ) * z + OCS.multBeta m 0) *
      OCS.canonicalProd (OCS.multGammaC m) (fun w ↦ w⁻¹) z := rfl
  rw [this, deriv_fun_mul hE hdP, hP, mul_zero, zero_add]
  exact mul_ne_zero (Complex.exp_ne_zero _) hP'

theorem multBary_injective (hw : OCS.IsMultWeight m a b) : Function.Injective (OCS.multBary m) :=
  (OCS.strictMono_multBary hw).injective

/-! ### `Q` and the list `compRemoved` -/

/-- `∏_{|j|<N} (z - γ_j - 1/2)`. -/
def compQ (m : ℝ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))

theorem prodLin_compRemoved (N : ℕ) (z : ℂ) : prodLin (compRemoved m N) z = compQ m N z := by
  unfold prodLin compRemoved compQ
  rw [List.map_map]
  exact Finset.prod_map_toList (Finset.Ioo (-(N : ℤ)) N)
    (fun j ↦ z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ))

theorem nodup_compRemoved (hw : OCS.IsMultWeight m a b) (N : ℕ) : (compRemoved m N).Nodup := by
  unfold compRemoved
  refine (Finset.nodup_toList _).map ?_
  intro i j h
  apply multBary_injective hw
  have := Complex.ofReal_injective h
  linarith

theorem compRemoved_im (N : ℕ) : ∀ t ∈ compRemoved m N, t.im = 0 := by
  intro t ht
  unfold compRemoved at ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 ht
  simp

theorem genA_shift_zero (hw : OCS.IsMultWeight m a b) (N : ℕ) :
    ∀ t ∈ compRemoved m N, genA m (t - 1 / 2) = 0 := by
  intro t ht
  unfold compRemoved at ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 ht
  rw [genA_eq_zero_iff hw]
  exact ⟨j, by push_cast; ring⟩

/-- `D · Q = A(· - 1/2)`. -/
theorem compD_mul_Q (hw : OCS.IsMultWeight m a b) (N : ℕ) (z : ℂ) :
    divZeros (compRemoved m N) (fun w ↦ genA m (w - 1 / 2)) z * compQ m N z =
      genA m (z - 1 / 2) := by
  rw [← prodLin_compRemoved]
  exact divZeros_mul_prodLin (nodup_compRemoved hw N) (genA_shift_zero hw N) z

theorem compB_conj_aux (hw : OCS.IsMultWeight m a b) (N : ℕ) (z : ℂ) :
    compB m N (conj z) = conj (compB m N z) := by
  unfold compB
  rw [map_mul, divZeros_conj (compRemoved_im N) (fun w ↦ ?_) z, map_prod]
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  · rw [← genA_conj hw]
    have : conj w - 1 / 2 = conj (w - 1 / 2) := by
      rw [map_sub, map_div₀, map_one, map_ofNat]
    rw [this]

/-! ### Zeros of `divZeros` -/

/-- One step of `divZeros`: for `F` entire with simple zeros and `F a = 0`,
`dslope F a` has the same zeros except `a`, and these are again simple. -/
theorem dslope_step {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hs : ∀ t, F t = 0 → deriv F t ≠ 0)
    {a : ℂ} (ha : F a = 0) :
    (∀ z, dslope F a z = 0 ↔ F z = 0 ∧ z ≠ a) ∧
      ∀ t, dslope F a t = 0 → deriv (dslope F a) t ≠ 0 := by
  have hG : Differentiable ℂ (dslope F a) := by
    intro z
    have h := (differentiableOn_dslope (s := (Set.univ : Set ℂ)) (c := a) (f := F)
      Filter.univ_mem).2 hF.differentiableOn
    exact (h z (Set.mem_univ z)).differentiableAt Filter.univ_mem
  have hmul : ∀ z, (z - a) * dslope F a z = F z := fun z ↦ by
    have := sub_smul_dslope F a z
    rwa [ha, sub_zero, smul_eq_mul] at this
  have key : ∀ z, dslope F a z = 0 ↔ F z = 0 ∧ z ≠ a := by
    intro z
    by_cases hz : z = a
    · subst hz
      rw [dslope_same]
      simp only [ne_eq, not_true_eq_false, and_false, iff_false]
      exact hs z ha
    · simp only [hz, ne_eq, not_false_eq_true, and_true]
      rw [← hmul z]
      simp [sub_eq_zero, hz]
  refine ⟨key, fun t ht ↦ ?_⟩
  obtain ⟨hFt, -⟩ := (key t).1 ht
  have hder : HasDerivAt F (dslope F a t + (t - a) * deriv (dslope F a) t) t := by
    have h1 : HasDerivAt (fun z ↦ (z - a) * dslope F a z)
        (1 * dslope F a t + (t - a) * deriv (dslope F a) t) t :=
      ((hasDerivAt_id t).sub_const a).mul (hG t).hasDerivAt
    have e : (fun z ↦ (z - a) * dslope F a z) = F := funext hmul
    rw [e, one_mul] at h1
    exact h1
  have := hs t hFt
  rw [hder.deriv, ht, zero_add] at this
  intro h0
  rw [h0, mul_zero] at this
  exact this rfl

theorem divZeros_zeros {l : List ℂ} (hl : l.Nodup) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hs : ∀ t, F t = 0 → deriv F t ≠ 0) (hF0 : ∀ t ∈ l, F t = 0) :
    (∀ z, divZeros l F z = 0 ↔ F z = 0 ∧ z ∉ l) ∧
      ∀ t, divZeros l F t = 0 → deriv (divZeros l F) t ≠ 0 := by
  induction l generalizing F with
  | nil => exact ⟨fun z ↦ by simp [divZeros], hs⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    have ha : F a = 0 := hF0 a (List.mem_cons_self ..)
    obtain ⟨hkey, hsG⟩ := dslope_step hF hs ha
    have hG : Differentiable ℂ (dslope F a) := by
      intro z
      have h := (differentiableOn_dslope (s := (Set.univ : Set ℂ)) (c := a) (f := F)
        Filter.univ_mem).2 hF.differentiableOn
      exact (h z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    have hG0 : ∀ t ∈ l, dslope F a t = 0 := fun t ht ↦
      (hkey t).2 ⟨hF0 t (List.mem_cons_of_mem _ ht), fun h ↦ hl.1 (h ▸ ht)⟩
    obtain ⟨ih1, ih2⟩ := ih hl.2 hG hsG hG0
    refine ⟨fun z ↦ ?_, ih2⟩
    simp only [divZeros]
    rw [ih1 z, hkey z]
    simp only [List.mem_cons, not_or]
    tauto

theorem divZeros_eq_zero_iff {l : List ℂ} (hl : l.Nodup) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hs : ∀ t, F t = 0 → deriv F t ≠ 0) (hF0 : ∀ t ∈ l, F t = 0) (z : ℂ) :
    divZeros l F z = 0 ↔ F z = 0 ∧ z ∉ l :=
  (divZeros_zeros hl hF hs hF0).1 z

/-- Interlacing: `γ_j < β_j < γ_{j+1}` for all `j` (given the choice of `N`). -/
theorem compBeta_interlace (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) (j : ℤ) :
    OCS.multBary m j < compBeta m N j ∧ compBeta m N j < OCS.multBary m (j + 1) := by
  by_cases hj : |j| < N
  · have h := OCS.strictMono_multBary hw (lt_add_one j)
    simp only [compBeta, hj, ite_true]
    constructor <;> linarith
  · have h := hN j (not_lt.1 hj)
    simp only [compBeta, hj, ite_false]
    constructor <;> linarith

theorem differentiable_genA_shift (hw : OCS.IsMultWeight m a b) :
    Differentiable ℂ (fun w : ℂ ↦ genA m (w - 1 / 2)) := by
  have hA := differentiable_genA hw
  have hs : Differentiable ℂ (fun w : ℂ ↦ w - 1 / 2) := differentiable_id.sub_const _
  exact hA.comp hs

theorem differentiable_compB (hw : OCS.IsMultWeight m a b) (N : ℕ) :
    Differentiable ℂ (compB m N) := by
  unfold compB
  refine (differentiable_divZeros _ ?_).mul (by fun_prop)
  exact differentiable_genA_shift hw

theorem compB_conj (hw : OCS.IsMultWeight m a b) (N : ℕ) (z : ℂ) :
    compB m N (conj z) = conj (compB m N z) := by
  exact compB_conj_aux hw N z

/-- The zero set of `B` is `{β_j}`, all simple. -/
theorem compB_eq_zero_iff (hw : OCS.IsMultWeight m a b) (N : ℕ) (z : ℂ) :
    compB m N z = 0 ↔ ∃ j : ℤ, z = (compBeta m N j : ℂ) := by
  have hFd : Differentiable ℂ (fun w ↦ genA m (w - 1 / 2)) := differentiable_genA_shift hw
  have hFs : ∀ t, genA m (t - 1 / 2) = 0 → deriv (fun w ↦ genA m (w - 1 / 2)) t ≠ 0 := by
    intro t ht
    have : deriv (fun w ↦ genA m (w - 1 / 2)) t = deriv (genA m) (t - 1 / 2) :=
      deriv_comp_sub_const (f := genA m) (a := 1 / 2) (x := t)
    rw [this]
    exact genA_simple hw ht
  have hD := divZeros_eq_zero_iff (nodup_compRemoved hw N) hFd hFs (genA_shift_zero hw N) z
  have hmemrem : z ∈ compRemoved m N ↔
      ∃ j ∈ Finset.Ioo (-(N : ℤ)) N, z = ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ) := by
    unfold compRemoved
    simp only [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  have hFz : genA m (z - 1 / 2) = 0 ↔ ∃ k : ℤ, z = ((OCS.multBary m k + 1 / 2 : ℝ) : ℂ) := by
    rw [genA_eq_zero_iff hw]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by push_cast; rw [← hk]; ring⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; push_cast; ring⟩
  have hP : (∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ))) = 0 ↔
      ∃ j ∈ Finset.Ioo (-(N : ℤ)) N, z = (compBeta m N j : ℂ) := by
    rw [Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  unfold compB
  rw [mul_eq_zero, hD, hP, hFz, hmemrem]
  constructor
  · rintro (⟨⟨k, hk⟩, hnot⟩ | ⟨j, -, hz⟩)
    · refine ⟨k, ?_⟩
      have hk' : ¬ (|k| < N) := by
        intro hlt
        exact hnot ⟨k, Finset.mem_Ioo.2 (abs_lt.1 hlt), hk⟩
      simp only [compBeta, hk', ite_false]
      rw [hk]
    · exact ⟨j, hz⟩
  · rintro ⟨k, hk⟩
    by_cases hlt : |k| < N
    · right
      exact ⟨k, Finset.mem_Ioo.2 (abs_lt.1 hlt), hk⟩
    · left
      simp only [compBeta, hlt, ite_false] at hk
      refine ⟨⟨k, hk⟩, ?_⟩
      rintro ⟨j, hj, hjz⟩
      rw [hk] at hjz
      have := Complex.ofReal_injective hjz
      have hkj : k = j := multBary_injective hw (by linarith)
      subst hkj
      exact hlt (abs_lt.2 (Finset.mem_Ioo.1 hj))

theorem compBeta_of_not_lt {N : ℕ} {j : ℤ} (hj : j ∉ Finset.Ioo (-(N : ℤ)) N) :
    compBeta m N j = OCS.multBary m j + 1 / 2 := by
  have : ¬ (|j| < N) := by
    rw [abs_lt]; intro h; exact hj (Finset.mem_Ioo.2 h)
  simp [compBeta, this]

theorem compBeta_injective (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) :
    Function.Injective (compBeta m N) := by
  intro j k h
  by_contra hjk
  have hmono := (OCS.strictMono_multBary hw).monotone
  obtain ⟨hj1, hj2⟩ := compBeta_interlace hw hN j
  obtain ⟨hk1, hk2⟩ := compBeta_interlace hw hN k
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have := hmono (show j + 1 ≤ k by omega); linarith
  · have := hmono (show k + 1 ≤ j by omega); linarith

/-- Simple zero of `P(z) = ∏_{j ∈ S} (z - β_j)` at `β_i`. -/
theorem deriv_compP_ne_zero (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {i : ℤ}
    (hi : i ∈ Finset.Ioo (-(N : ℤ)) N) :
    deriv (fun z : ℂ ↦ ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ)))
      (compBeta m N i : ℂ) ≠ 0 := by
  have e : (fun z : ℂ ↦ ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ))) =
      fun z ↦ (z - (compBeta m N i : ℂ)) *
        ∏ j ∈ (Finset.Ioo (-(N : ℤ)) N).erase i, (z - (compBeta m N j : ℂ)) := by
    funext z
    rw [Finset.mul_prod_erase _ (fun j ↦ z - (compBeta m N j : ℂ)) hi]
  rw [e]
  have hG : Differentiable ℂ (fun z : ℂ ↦
      ∏ j ∈ (Finset.Ioo (-(N : ℤ)) N).erase i, (z - (compBeta m N j : ℂ))) := by fun_prop
  have h1 : HasDerivAt (fun z : ℂ ↦ (z - (compBeta m N i : ℂ)) *
      ∏ j ∈ (Finset.Ioo (-(N : ℤ)) N).erase i, (z - (compBeta m N j : ℂ)))
      (1 * ∏ j ∈ (Finset.Ioo (-(N : ℤ)) N).erase i, ((compBeta m N i : ℂ) - (compBeta m N j : ℂ)) +
        ((compBeta m N i : ℂ) - (compBeta m N i : ℂ)) * deriv (fun z : ℂ ↦
          ∏ j ∈ (Finset.Ioo (-(N : ℤ)) N).erase i, (z - (compBeta m N j : ℂ)))
          (compBeta m N i : ℂ)) (compBeta m N i : ℂ) :=
    ((hasDerivAt_id (compBeta m N i : ℂ)).sub_const (compBeta m N i : ℂ)).mul
      (hG (compBeta m N i : ℂ)).hasDerivAt
  rw [h1.deriv]
  simp only [sub_self, zero_mul, add_zero, one_mul]
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [sub_ne_zero]
  intro h
  have := Complex.ofReal_injective h
  exact (Finset.ne_of_mem_erase hj) ((compBeta_injective hw hN this).symm)

/-- The zeros of `B` are simple. -/
theorem compB_simple (hw : OCS.IsMultWeight m a b) {N : ℕ}
    (hN : ∀ j : ℤ, N ≤ |j| → 1 / 2 < OCS.multBary m (j + 1) - OCS.multBary m j) {t : ℂ}
    (ht : compB m N t = 0) : deriv (compB m N) t ≠ 0 := by
  have hFd : Differentiable ℂ (fun w ↦ genA m (w - 1 / 2)) := differentiable_genA_shift hw
  have hFs : ∀ t, genA m (t - 1 / 2) = 0 → deriv (fun w ↦ genA m (w - 1 / 2)) t ≠ 0 := by
    intro t ht
    have : deriv (fun w ↦ genA m (w - 1 / 2)) t = deriv (genA m) (t - 1 / 2) :=
      deriv_comp_sub_const (f := genA m) (a := 1 / 2) (x := t)
    rw [this]
    exact genA_simple hw ht
  obtain ⟨hD, hDs⟩ := divZeros_zeros (nodup_compRemoved hw N) hFd hFs (genA_shift_zero hw N)
  set D := divZeros (compRemoved m N) (fun w ↦ genA m (w - 1 / 2))
  set P : ℂ → ℂ := fun z ↦ ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ)) with hP
  have hDd : Differentiable ℂ D := differentiable_divZeros _ hFd
  have hPd : Differentiable ℂ P := by rw [hP]; fun_prop
  have hB : compB m N = fun z ↦ D z * P z := rfl
  have hPz : ∀ z, P z = 0 ↔ ∃ j ∈ Finset.Ioo (-(N : ℤ)) N, z = (compBeta m N j : ℂ) := by
    intro z
    rw [hP]
    simp only
    rw [Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hmemrem : ∀ z, z ∈ compRemoved m N ↔
      ∃ j ∈ Finset.Ioo (-(N : ℤ)) N, z = ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ) := by
    intro z
    unfold compRemoved
    simp only [List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  have hder : deriv (compB m N) t = deriv D t * P t + D t * deriv P t := by
    rw [hB]; exact deriv_fun_mul (hDd t) (hPd t)
  rw [hB] at ht
  simp only at ht
  rw [hder]
  rcases mul_eq_zero.1 ht with h | h
  · -- D t = 0
    have hPt : P t ≠ 0 := by
      intro hP0
      obtain ⟨j, hj, rfl⟩ := (hPz t).1 hP0
      obtain ⟨hF, hnot⟩ := (hD _).1 h
      rw [genA_eq_zero_iff hw] at hF
      obtain ⟨k, hk⟩ := hF
      have hk' : (compBeta m N j : ℂ) = ((OCS.multBary m k + 1 / 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_add] ; push_cast at hk ⊢; rw [← hk]; ring
      have hkS : k ∉ Finset.Ioo (-(N : ℤ)) N := fun hkS ↦ hnot ((hmemrem _).2 ⟨k, hkS, hk'⟩)
      have : compBeta m N j = compBeta m N k := by
        rw [compBeta_of_not_lt hkS]; exact_mod_cast hk'
      exact hkS (compBeta_injective hw hN this ▸ hj)
    rw [h, zero_mul, add_zero]
    exact mul_ne_zero (hDs t h) hPt
  · -- P t = 0
    obtain ⟨j, hj, rfl⟩ := (hPz t).1 h
    have hDt : D (compBeta m N j : ℂ) ≠ 0 := by
      intro hD0
      obtain ⟨hF, hnot⟩ := (hD _).1 hD0
      exact hnot ((hmemrem _).2 (by
        rw [genA_eq_zero_iff hw] at hF
        obtain ⟨k, hk⟩ := hF
        have hk' : (compBeta m N j : ℂ) = ((OCS.multBary m k + 1 / 2 : ℝ) : ℂ) := by
          push_cast at hk ⊢; rw [← hk]; ring
        have hkS : k ∈ Finset.Ioo (-(N : ℤ)) N := by
          by_contra hkS
          have : compBeta m N j = compBeta m N k := by
            rw [compBeta_of_not_lt hkS]; exact_mod_cast hk'
          exact hkS (compBeta_injective hw hN this ▸ hj)
        exact ⟨k, hkS, hk'⟩))
    have hPs := deriv_compP_ne_zero hw hN hj
    rw [h, mul_zero, zero_add]
    exact mul_ne_zero hDt hPs

/-- `B(z) = A(z - 1/2) P(z) / Q(z)` off the zeros of `Q`; in particular `B(z) / A(z - 1/2) → 1`
as `|z| → ∞` away from `ℝ`-neighbourhoods of `Γ + 1/2`. -/
theorem compB_mul_Q (hw : OCS.IsMultWeight m a b) (N : ℕ) (z : ℂ) :
    compB m N z * ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - ((OCS.multBary m j + 1 / 2 : ℝ) : ℂ)) =
      genA m (z - 1 / 2) * ∏ j ∈ Finset.Ioo (-(N : ℤ)) N, (z - (compBeta m N j : ℂ)) := by
  have h := compD_mul_Q hw N z
  unfold compQ at h
  unfold compB
  rw [← h]
  ring

/-- `|A| ≃ e^U` for `|Im z| ≥ 1` (estimate (3)) and `|A| e^{-U} ≃ dist(z, Γ)` for `|Im z| ≤ 1`
(estimate (2)), repackaged: for all `z`,
`c₁ e^{U} min(1, dist(z,Γ)) ≤ |A| ≤ c₂ e^{U} min(1, dist(z,Γ))`. -/
theorem norm_genA_comparable (hw : OCS.IsMultWeight m a b) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℂ,
      c₁ * Real.exp (OCS.multU m 0 z) * min 1 (infDist z (OCS.multGammaC m)) ≤ ‖genA m z‖ ∧
      ‖genA m z‖ ≤ c₂ * Real.exp (OCS.multU m 0 z) * min 1 (infDist z (OCS.multGammaC m)) := by
  exact Comparable.norm_multF_comparable hw

/-- **Polynomial Hermite–Biehler**: if `a_0 < b_0 < a_1 < b_1 < … < a_n < b_n` are real then
`∏ (z - b_k)/(z - a_k)` has positive imaginary part on `Im z > 0` (the arguments of the factors add
up to a number in `(0, π)`). -/
theorem im_prod_div_pos {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k, a k < b k) (hba : ∀ k : Fin n, b k.castSucc < a k.succ) {z : ℂ} (hz : 0 < z.im) :
    0 < (∏ k, ((z - b k) / (z - a k))).im := by
  exact im_prod_div_pos' hab hba hz

end CompanionLemmas

end FF
