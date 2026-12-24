module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Equimeasurable
public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Equimeasurability of a function and its decreasing rearrangement

`‖f‖ₑ` (on `α` with the measure `μ`) and `f^*` (on `ℝ≥0∞` with the Lebesgue measure) have the same
distribution function (`distribution_rearrangement`). Hence their laws agree above every threshold
`T` beyond which the distribution function of `f` is finite
(`restrict_Ioi_map_enorm_eq_of_distribution_eq`). This file specialises the consequences for
measures of preimages and for integrals to the rearrangement.

## Main results

* `restrict_Ioi_map_enorm_eq_restrict_Ioi_map_rearrangement`: the laws of `‖f‖ₑ` and `f^*` agree
  on `Ioi T`.
* `measure_enorm_mem_eq_volume_rearrangement_mem_of_subset_Ioi` and its variants:
  `μ {x | ‖f x‖ₑ ∈ s} = volume {t | f^*(t) ∈ s}` for measurable `s ⊆ Ioi T`.
* `lintegral_comp_rearrangement_of_le`, `lintegral_comp_rearrangement`:
  `∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (f^*(t))`; in particular `lintegral_rearrangement_pow` and
  `eLpNorm_rearrangement`.

## References

* Many statements were initially taken from
  https://github.com/fpvandoorn/BonnAnalysis/blob/master/BonnAnalysis/LorentzSpace.lean
-/

-- Upstreaming status: should go to mathlib after `distribution`.

@[expose] public section

noncomputable section

open ENNReal

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α}

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

/-! ### Measures of preimages -/

/-- Above a threshold `T` such that the distribution function of `f` is finite at all larger
thresholds, the pushforwards of `μ` under `‖f‖ₑ` and of the Lebesgue measure under `f^*` agree. -/
lemma restrict_Ioi_map_enorm_eq_restrict_Ioi_map_rearrangement (hf : AEStronglyMeasurable f μ)
    {T : ℝ≥0∞} (hT : ∀ t > T, distribution f t μ ≠ ∞) :
    (μ.map (‖f ·‖ₑ)).restrict (Set.Ioi T)
      = (volume.map (rearrangement f · μ)).restrict (Set.Ioi T) :=
  restrict_Ioi_map_enorm_eq_of_distribution_eq hf measurable_rearrangement.aestronglyMeasurable
    (fun _ _ ↦ distribution_rearrangement.symm) hT

lemma measure_enorm_mem_eq_volume_rearrangement_mem_of_subset_Ioi (hf : AEStronglyMeasurable f μ)
    {s : Set ℝ≥0∞} (hs : MeasurableSet s) {T : ℝ≥0∞} (hsT : s ⊆ Set.Ioi T)
    (hT : ∀ t > T, distribution f t μ ≠ ∞) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} :=
  measure_enorm_mem_eq_of_distribution_eq hf measurable_rearrangement.aestronglyMeasurable
    (fun _ _ ↦ distribution_rearrangement.symm) hT hs hsT

/-- If the distribution function of `f` is finite at all positive thresholds, then `‖f‖ₑ` and `f^*`
are equimeasurable on sets not containing `0`. -/
lemma measure_enorm_mem_eq_volume_rearrangement_mem_of_distribution_ne_top
    (hf : AEStronglyMeasurable f μ) (hf' : ∀ t > 0, distribution f t μ ≠ ∞) {s : Set ℝ≥0∞}
    (hs : MeasurableSet s) (zero_notin_s : 0 ∉ s) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} :=
  measure_enorm_mem_eq_volume_rearrangement_mem_of_subset_Ioi hf hs
    (fun _ hx ↦ pos_iff_ne_zero.mpr fun h ↦ zero_notin_s (h ▸ hx)) hf'

lemma measure_enorm_mem_eq_volume_rearrangement_mem (hf : AEStronglyMeasurable f μ)
    {s : Set ℝ≥0∞} (hs : MeasurableSet s) (inf_not_mem : sInf s ∉ s)
    (hs' : ∀ t ∈ s, distribution f t μ ≠ ∞) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} := by
  refine measure_enorm_mem_eq_volume_rearrangement_mem_of_subset_Ioi hf hs
    (fun x hx ↦ (sInf_le hx).lt_of_ne fun h ↦ inf_not_mem (h ▸ hx)) fun t ht ↦ ?_
  obtain ⟨u, hu, hut⟩ := sInf_lt_iff.mp ht
  exact ne_top_of_le_ne_top (hs' u hu) (distribution_mono_right hut.le)

/-! ### Integrals -/

/-- `∫⁻ g ∘ ‖f‖ₑ ∂μ = ∫⁻ g ∘ f^*` for measurable `g` vanishing up to a threshold `T` beyond which
the distribution function of `f` is finite. -/
lemma lintegral_comp_rearrangement_of_le (hf : AEStronglyMeasurable f μ) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) {T : ℝ≥0∞} (hT : ∀ t > T, distribution f t μ ≠ ∞)
    (hgT : ∀ s ≤ T, g s = 0) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) :=
  lintegral_comp_enorm_eq_of_distribution_eq hf measurable_rearrangement.aestronglyMeasurable
    (fun _ _ ↦ distribution_rearrangement.symm) hT hg hgT

/-- `∫⁻ g ∘ ‖f‖ₑ ∂μ = ∫⁻ g ∘ f^*` for measurable `g` with `g 0 = 0`, provided that `g` is bounded
away from `0` above every positive threshold at which the distribution function of `f` is
infinite. -/
lemma lintegral_comp_rearrangement (hf : AEStronglyMeasurable f μ) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) (g_zero : g 0 = 0)
    (hg' : ∀ t > 0, distribution f t μ = ∞ → ∃ S > 0, ∀ y > t, S < g y) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) := by
  by_cases h : ∀ t > 0, distribution f t μ ≠ ∞
  · exact lintegral_comp_rearrangement_of_le hf hg h fun s hs ↦ nonpos_iff_eq_zero.mp hs ▸ g_zero
  -- Otherwise both integrals are at least `S * distribution f t μ = ∞` (Markov's inequality).
  push Not at h
  obtain ⟨t, ht, hdt⟩ := h
  obtain ⟨S, hS, hgS⟩ := hg' t ht hdt
  have h₁ : ∞ ≤ ∫⁻ x, g ‖f x‖ₑ ∂μ := by
    rw [← ENNReal.mul_top hS.ne', ← hdt]
    exact (mul_le_mul_right (measure_mono fun _ hx ↦ (hgS _ hx).le) S).trans
      (mul_meas_ge_le_lintegral₀ (hg.comp_aemeasurable hf.enorm) S)
  have h₂ : ∞ ≤ ∫⁻ s, g (rearrangement f s μ) := by
    rw [← ENNReal.mul_top hS.ne', ← hdt, ← distribution_rearrangement]
    exact (mul_le_mul_right (measure_mono fun _ hx ↦ (hgS _ hx).le) S).trans
      (mul_meas_ge_le_lintegral₀ (hg.comp measurable_rearrangement).aemeasurable S)
  rw [top_le_iff.mp h₁, top_le_iff.mp h₂]

lemma lintegral_comp_rearrangement_of_strictMono (hf : AEStronglyMeasurable f μ)
    {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (g_zero : g 0 = 0) (hg' : StrictMono g) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) :=
  lintegral_comp_rearrangement hf hg g_zero fun t ht _ ↦ ⟨g t, g_zero ▸ hg' ht, fun _ hy ↦ hg' hy⟩

lemma lintegral_rearrangement_pow (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ t, rearrangement f t μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
  (lintegral_comp_rearrangement_of_strictMono hf (g := (· ^ p)) (by fun_prop) (by simpa)
    (ENNReal.strictMono_rpow_of_pos hp)).symm

lemma lintegral_rearrangement (hf : AEStronglyMeasurable f μ) :
    ∫⁻ t, rearrangement f t μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
  (lintegral_comp_rearrangement_of_strictMono hf measurable_id rfl strictMono_id).symm

lemma eLpNorm'_rearrangement (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm' (rearrangement f · μ) p volume = eLpNorm' f p μ := by
  simp only [eLpNorm', enorm_eq_self, lintegral_rearrangement_pow hf hp]

lemma eLpNorm_rearrangement (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} :
    eLpNorm (rearrangement f · μ) p volume = eLpNorm f p μ := by
  have hf' : AEStronglyMeasurable (rearrangement f · μ) volume :=
    measurable_rearrangement.aestronglyMeasurable
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [eLpNorm, hf, hf']
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hf', eLpNormEssSup_rearrangement]
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hf, eLpNorm_eq_eLpNorm' hp0 hp_top hf',
    eLpNorm'_rearrangement hf (ENNReal.toReal_pos hp0 hp_top)]

end ContinuousENorm

section ENormedAddMonoid

variable [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}

lemma measure_enorm_mem_eq_volume_rearrangement_mem_of_measure_support_lt_top
    (hf : AEStronglyMeasurable f μ) (hf' : μ f.support < ∞) {s : Set ℝ≥0∞}
    (hs : MeasurableSet s) (zero_notin_s : 0 ∉ s) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} := by
  rw [← distribution_zero_eq_measure_support] at hf'
  exact measure_enorm_mem_eq_volume_rearrangement_mem_of_distribution_ne_top hf
    (fun _ _ ↦ ((distribution_mono_right zero_le).trans_lt hf').ne) hs zero_notin_s

end ENormedAddMonoid

end MeasureTheory
