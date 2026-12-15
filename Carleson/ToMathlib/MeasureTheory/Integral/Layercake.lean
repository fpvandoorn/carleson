/-
Copyright (c) 2022 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
-/
module

public import Carleson.ToMathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The layer cake formula for the distribution function

For a.e.-measurable `f : α → ℝ≥0∞` and `g : ℝ≥0∞ → ℝ≥0∞`,
`∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, distribution f t μ * g t`, where `t` ranges over
`ℝ≥0∞` with the measure `volume` from `Carleson.ToMathlib.MeasureTheory.Measure.NNReal`. In
contrast to mathlib's `MeasureTheory.lintegral_comp_eq_lintegral_meas_lt_mul`, `f` may take the
value `∞` and the measure `μ` is arbitrary. The proof is by induction over measurable functions
(indicators of measurable sets, sums of functions with disjoint supports, monotone limits).

## Main results

* `lintegral_comp_eq_lintegral_distribution_mul`: the general layer cake formula, and
  `lintegral_comp_enorm_eq_lintegral_distribution_mul` for `‖f‖ₑ`.
* `lintegral_eq_lintegral_distribution`, `lintegral_enorm_eq_lintegral_distribution`:
  `∫⁻ ‖f‖ₑ ∂μ = ∫⁻ t, distribution f t μ`.
* `lintegral_enorm_rpow_eq_lintegral_distribution`:
  `∫⁻ ‖f‖ₑ ^ p ∂μ = ENNReal.ofReal p * ∫⁻ t, distribution f t μ * t ^ (p - 1)` for `p > 0`.

## Tags

layer cake representation, Cavalieri's principle, tail probability formula
-/

public section

noncomputable section

open NNReal ENNReal Set Function

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-! ### Integrals over `Iio y` in `ℝ≥0∞` -/

section Iio

variable {ν : Measure ℝ≥0∞} {g : ℝ≥0∞ → ℝ≥0∞}

lemma monotone_setLIntegral_Iio : Monotone fun y : ℝ≥0∞ ↦ ∫⁻ t in Iio y, g t ∂ν :=
  fun _ _ h ↦ lintegral_mono_set (Iio_subset_Iio h)

lemma measurable_setLIntegral_Iio : Measurable fun y : ℝ≥0∞ ↦ ∫⁻ t in Iio y, g t ∂ν :=
  monotone_setLIntegral_Iio.measurable

lemma setLIntegral_Iio_iSup {a : ℕ → ℝ≥0∞} (ha : Monotone a) :
    ∫⁻ t in Iio (⨆ n, a n), g t ∂ν = ⨆ n, ∫⁻ t in Iio (a n), g t ∂ν := by
  rw [← iUnion_Iio_eq_Iio_iSup, setLIntegral_iUnion_of_directed]
  intro n m
  exact ⟨max n m, Iio_subset_Iio (ha (le_max_left n m)), Iio_subset_Iio (ha (le_max_right n m))⟩

end Iio

/-! ### The layer cake formula -/

section Layercake

variable {f : α → ℝ≥0∞} {g : ℝ≥0∞ → ℝ≥0∞}

private lemma lintegral_comp_eq_lintegral_distribution_mul_indicator (hg : AEMeasurable g)
    (c : ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    ∫⁻ ω, (∫⁻ t in Iio (s.indicator (fun _ ↦ c) ω), g t) ∂μ
      = ∫⁻ t, distribution (s.indicator fun _ ↦ c) t μ * g t := by
  have : (fun ω ↦ ∫⁻ t in Iio (s.indicator (fun _ ↦ c) ω), g t)
      = s.indicator fun _ ↦ ∫⁻ t in Iio c, g t := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  simp_rw [this, distribution_indicator_const, enorm_eq_self, ← indicator_mul_left]
  rw [lintegral_indicator_const hs, lintegral_indicator measurableSet_Iio,
    lintegral_const_mul'' _ hg.restrict, mul_comm]

private lemma lintegral_comp_eq_lintegral_distribution_mul_add (hg : AEMeasurable g)
    {f F : α → ℝ≥0∞} (hfF : Disjoint f.support F.support) (hf : Measurable f) (hF : Measurable F)
    (h₁ : ∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, distribution f t μ * g t)
    (h₂ : ∫⁻ ω, (∫⁻ t in Iio (F ω), g t) ∂μ = ∫⁻ t, distribution F t μ * g t) :
    ∫⁻ ω, (∫⁻ t in Iio ((f + F) ω), g t) ∂μ = ∫⁻ t, distribution (f + F) t μ * g t := by
  have (ω : α) : ∫⁻ t in Iio ((f + F) ω), g t
      = (∫⁻ t in Iio (f ω), g t) + ∫⁻ t in Iio (F ω), g t := by
    by_cases hω : f ω = 0
    · simp [hω]
    · simp [notMem_support.mp (disjoint_left.mp hfF hω)]
  have hm : Measurable fun ω ↦ ∫⁻ t in Iio (f ω), g t := measurable_setLIntegral_Iio.comp hf
  simp_rw [this, distribution_add_of_disjoint_support hfF hF.aestronglyMeasurable, add_mul]
  have hd : AEMeasurable fun t ↦ distribution f t μ * g t :=
    measurable_distribution.aemeasurable.mul hg
  rw [lintegral_add_left hm, lintegral_add_left' hd, h₁, h₂]

private lemma lintegral_comp_eq_lintegral_distribution_mul_iSup (hg : AEMeasurable g)
    {fs : ℕ → α → ℝ≥0∞} (hfs : ∀ n, Measurable (fs n)) (hmono : Monotone fs)
    (h : ∀ n, ∫⁻ ω, (∫⁻ t in Iio (fs n ω), g t) ∂μ = ∫⁻ t, distribution (fs n) t μ * g t) :
    ∫⁻ ω, (∫⁻ t in Iio (⨆ n, fs n ω), g t) ∂μ
      = ∫⁻ t, distribution (fun x ↦ ⨆ n, fs n x) t μ * g t := by
  have hm (n : ℕ) : Measurable fun ω ↦ ∫⁻ t in Iio (fs n ω), g t :=
    measurable_setLIntegral_Iio.comp (hfs n)
  simp_rw [setLIntegral_Iio_iSup fun _ _ hnm ↦ hmono hnm _, distribution_iSup hmono,
    ENNReal.iSup_mul]
  rw [lintegral_iSup hm fun _ _ hnm ω ↦ monotone_setLIntegral_Iio (g := g) (hmono hnm ω),
    lintegral_iSup' (fun n ↦ (measurable_distribution.aemeasurable.mul hg :
      AEMeasurable fun t ↦ distribution (fs n) t μ * g t))
      (ae_of_all _ fun t _ _ hnm ↦ by
        dsimp only
        gcongr
        exact ae_of_all _ fun x ↦ by simpa using hmono hnm x)]
  exact iSup_congr h

/-- An auxiliary version of the layer cake formula for measurable `f`, see
`lintegral_comp_eq_lintegral_distribution_mul`. -/
theorem lintegral_comp_eq_lintegral_distribution_mul_of_measurable (μ : Measure α)
    (hf : Measurable f) (hg : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, distribution f t μ * g t := by
  refine Measurable.ennreal_induction
    (motive := fun f ↦ ∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, distribution f t μ * g t)
    (fun c s hs ↦ lintegral_comp_eq_lintegral_distribution_mul_indicator hg c hs)
    (fun f F hfF hf hF h₁ h₂ ↦
      lintegral_comp_eq_lintegral_distribution_mul_add hg hfF hf hF h₁ h₂)
    (fun fs hfs hmono h ↦ lintegral_comp_eq_lintegral_distribution_mul_iSup hg hfs hmono h) hf

/-- The layer cake formula / **Cavalieri's principle** / tail probability formula:
for a.e.-measurable `f : α → ℝ≥0∞` and `g : ℝ≥0∞ → ℝ≥0∞`, we have
`∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, distribution f t μ * g t`. -/
theorem lintegral_comp_eq_lintegral_distribution_mul (μ : Measure α)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, distribution f t μ * g t := by
  convert lintegral_comp_eq_lintegral_distribution_mul_of_measurable μ hf.measurable_mk hg
    using 1
  · apply lintegral_congr_ae
    filter_upwards [hf.ae_eq_mk] with ω hω
    rw [hω]
  · congr with t
    rw [distribution_congr_ae hf.ae_eq_mk]

theorem lintegral_comp_enorm_eq_lintegral_distribution_mul [TopologicalSpace ε] [ContinuousENorm ε]
    {f : α → ε} (hf : AEStronglyMeasurable f μ) (hg : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in Iio ‖f ω‖ₑ, g t) ∂μ = ∫⁻ t, distribution f t μ * g t := by
  simpa using lintegral_comp_eq_lintegral_distribution_mul μ hf.enorm hg

/-- The standard case of the layer cake formula / Cavalieri's principle / tail probability formula:
`∫⁻ ω, f ω ∂μ = ∫⁻ t, distribution f t μ`. -/
theorem lintegral_eq_lintegral_distribution (μ : Measure α) (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ t, distribution f t μ := by
  have key :=
    lintegral_comp_eq_lintegral_distribution_mul μ hf (aemeasurable_const (b := 1))
  simp_rw [mul_one] at key
  rw [← key]
  congr with ω
  rw [setLIntegral_const, ENNReal.volume_Iio, one_mul]

theorem lintegral_enorm_eq_lintegral_distribution [TopologicalSpace ε] [ContinuousENorm ε]
    {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ t, distribution f t μ := by
  simpa using lintegral_eq_lintegral_distribution μ hf.enorm

/-- A variant of the layer cake formula with the sets `{ω | t ≤ f ω}` instead of the superlevel
sets `{ω | t < f ω}`. -/
theorem lintegral_comp_eq_lintegral_meas_le_mul' (μ : Measure α)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g) :
    ∫⁻ ω, (∫⁻ t in Iio (f ω), g t) ∂μ = ∫⁻ t, μ {a : α | t ≤ f a} * g t := by
  rw [lintegral_comp_eq_lintegral_distribution_mul μ hf hg]
  simp only [distribution, enorm_eq_self]
  apply lintegral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ volume f] with t ht
  rw [ht]

/-- A variant of `lintegral_eq_lintegral_distribution` with the sets `{ω | t ≤ f ω}`. -/
theorem lintegral_eq_lintegral_meas_le' (μ : Measure α) (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ t, μ {a : α | t ≤ f a} := by
  rw [lintegral_eq_lintegral_distribution μ hf]
  simp only [distribution, enorm_eq_self]
  apply lintegral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt μ volume f] with t ht
  rw [ht]

--TODO: prove version of `meas_le_ae_eq_meas_lt` for distribution

end Layercake

/-! ### Powers -/

section Powers

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

/-- The layer cake formula for `‖f‖ₑ ^ p`. -/
theorem lintegral_enorm_rpow_eq_lintegral_distribution (hf : AEStronglyMeasurable f μ) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal p * ∫⁻ t, distribution f t μ * t ^ (p - 1) := by
  have hG (s : ℝ≥0∞) : ∫⁻ t in Iio s, t ^ (p - 1) = s ^ p / ENNReal.ofReal p := by
    rw [setLIntegral_Iio_rpow (by linarith), sub_add_cancel]
  have key := lintegral_comp_enorm_eq_lintegral_distribution_mul hf
    (g := fun t ↦ t ^ (p - 1)) (by fun_prop)
  simp_rw [hG] at key
  rw [← key, ← lintegral_const_mul' _ _ ofReal_ne_top]
  congr with x
  rw [ENNReal.mul_div_cancel (ofReal_pos.mpr hp).ne' ofReal_ne_top]

end Powers

/-! ### Layer cake formulas with integrals over `Ioi (0 : ℝ)` -/

section DistributionLayercake

variable {α' E : Type*} {m' : MeasurableSpace α'} {ν : Measure α'}

lemma lintegral_norm_pow_eq_distribution [TopologicalSpace E] [ContinuousENorm E] {g : α' → E}
    (hg : AEStronglyMeasurable g ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂ν =
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * distribution g (.ofReal t) ν := by
  rw [lintegral_enorm_rpow_eq_lintegral_distribution hg hp,
    ← lintegral_const_mul' _ _ ofReal_ne_top, lintegral_ennreal_eq_lintegral_Ioi_ofReal]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ofReal_mul hp.le, ← ofReal_rpow_of_pos ht]
  ring

/-- The layer cake formula for `eLpNorm`, with an integral over `Ioi (0 : ℝ)`. -/
lemma eLpNorm_eq_distribution [TopologicalSpace E] [ContinuousENorm E] {g : α' → E}
    (hg : AEStronglyMeasurable g ν) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (.ofReal p) ν =
    (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), distribution g (.ofReal t) ν *
        ENNReal.ofReal (t ^ (p - 1))) ^ p⁻¹ := by
  unfold eLpNorm
  split_ifs with sgn_p sz_p
  · exact False.elim (not_le_of_gt hp (ofReal_eq_zero.mp sgn_p))
  · exact False.elim (coe_ne_top sz_p)
  · unfold eLpNorm'
    rw [toReal_ofReal hp.le, one_div]
    congr 1
    rw [← lintegral_const_mul' _ _ (by finiteness), lintegral_norm_pow_eq_distribution hg hp]
    congr 1 with x; rw [ofReal_mul] <;> [ring; positivity]

end DistributionLayercake

end MeasureTheory
