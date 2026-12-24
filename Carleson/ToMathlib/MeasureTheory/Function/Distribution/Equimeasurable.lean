module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Functions with the same distribution function

The distribution function `t ↦ distribution f t μ` of `f` is the tail `t ↦ μ.map (‖f ·‖ₑ) (Ioi t)`
of the law of `‖f‖ₑ`. Conversely, it determines that law above every threshold `T` beyond which it
is finite. Hence two functions `f` and `g` with the same distribution function (on possibly
different measure spaces) are equimeasurable there: measures of preimages under `‖f‖ₑ` and `‖g‖ₑ`
and integrals of `G ∘ ‖f‖ₑ` and `G ∘ ‖g‖ₑ` agree.

Below `T`, the distribution function does not determine the law: if `f` takes the values
`T - 1 / (n + 1)` and `g` the value `T` on countably many atoms of measure `1`, then both have
distribution function `t ↦ if t < T then ∞ else 0`, but `‖g‖ₑ = T` on a set of infinite measure and
`‖f‖ₑ = T` on the empty set.

## Main results

* `MeasureTheory.restrict_Ioi_map_enorm_eq_of_distribution_eq`: if `f` and `g` have the same
  distribution function above `T` and it is finite there, then the laws of `‖f‖ₑ` and `‖g‖ₑ` agree
  on `Ioi T`.
* `MeasureTheory.measure_enorm_mem_eq_of_distribution_eq`,
  `MeasureTheory.lintegral_comp_enorm_eq_of_distribution_eq`: the corresponding statements for
  measures of preimages and for integrals.
-/

-- Upstreaming status: should go to mathlib together with `distribution`.

@[expose] public section

noncomputable section

open ENNReal Set

namespace MeasureTheory

variable {α β ε ε' : Type*} {m : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β} [TopologicalSpace ε] [ContinuousENorm ε] [TopologicalSpace ε']
  [ContinuousENorm ε'] {f : α → ε} {g : β → ε'} {T : ℝ≥0∞}

/-- The distribution function is the tail of the law of `‖f‖ₑ`. -/
lemma map_enorm_apply_Ioi (hf : AEStronglyMeasurable f μ) (t : ℝ≥0∞) :
    μ.map (‖f ·‖ₑ) (Ioi t) = distribution f t μ :=
  Measure.map_apply_of_aemeasurable hf.enorm measurableSet_Ioi

/-- Auxiliary version of `restrict_Ioi_map_enorm_eq_of_distribution_eq`, assuming that the
distribution function of `f` is finite at `T`. -/
lemma restrict_Ioi_map_enorm_eq_of_distribution_eq_of_ne_top (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν) (h : ∀ t ≥ T, distribution f t μ = distribution g t ν)
    (hT : distribution f T μ ≠ ∞) :
    (μ.map (‖f ·‖ₑ)).restrict (Ioi T) = (ν.map (‖g ·‖ₑ)).restrict (Ioi T) := by
  have hIoi (t : ℝ≥0∞) :
      (μ.map (‖f ·‖ₑ)).restrict (Ioi T) (Ioi t) = (ν.map (‖g ·‖ₑ)).restrict (Ioi T) (Ioi t) := by
    rw [Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
      Ioi_inter_Ioi, map_enorm_apply_Ioi hf, map_enorm_apply_Ioi hg, h _ le_sup_right]
  have : IsFiniteMeasure ((μ.map (‖f ·‖ₑ)).restrict (Ioi T)) :=
    ⟨by rw [Measure.restrict_apply_univ, map_enorm_apply_Ioi hf]; exact hT.lt_top⟩
  refine ext_of_generate_finite _ (borel_eq_generateFrom_Ioi ℝ≥0∞) isPiSystem_Ioi ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact hIoi t
  · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, map_enorm_apply_Ioi hf,
      map_enorm_apply_Ioi hg, h T le_rfl]

/-- If `f` and `g` have the same distribution function above `T` and it is finite there, then the
laws of `‖f‖ₑ` and `‖g‖ₑ` agree on `Ioi T`. -/
lemma restrict_Ioi_map_enorm_eq_of_distribution_eq (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν) (h : ∀ t > T, distribution f t μ = distribution g t ν)
    (hT : ∀ t > T, distribution f t μ ≠ ∞) :
    (μ.map (‖f ·‖ₑ)).restrict (Ioi T) = (ν.map (‖g ·‖ₑ)).restrict (Ioi T) := by
  rcases eq_or_ne T ∞ with rfl | hT'
  · simp
  obtain ⟨u, -, hu, hu_lim⟩ := exists_seq_strictAnti_tendsto' hT'.lt_top
  have : Ioi T = ⋃ n, Ioi (u n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨fun hx ↦ (hu_lim.eventually (gt_mem_nhds hx)).exists, fun ⟨n, hn⟩ ↦ (hu n).1.trans hn⟩
  rw [this, Measure.restrict_iUnion_congr]
  exact fun n ↦ restrict_Ioi_map_enorm_eq_of_distribution_eq_of_ne_top hf hg
    (fun t ht ↦ h t ((hu n).1.trans_le ht)) (hT _ (hu n).1)

lemma measure_enorm_mem_eq_of_distribution_eq (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν) (h : ∀ t > T, distribution f t μ = distribution g t ν)
    (hT : ∀ t > T, distribution f t μ ≠ ∞) {s : Set ℝ≥0∞} (hs : MeasurableSet s)
    (hsT : s ⊆ Ioi T) :
    μ {x | ‖f x‖ₑ ∈ s} = ν {y | ‖g y‖ₑ ∈ s} := by
  have := DFunLike.congr_fun (restrict_Ioi_map_enorm_eq_of_distribution_eq hf hg h hT) s
  rwa [Measure.restrict_apply hs, Measure.restrict_apply hs, inter_eq_left.mpr hsT,
    Measure.map_apply_of_aemeasurable hf.enorm hs,
    Measure.map_apply_of_aemeasurable hg.enorm hs] at this

lemma lintegral_comp_enorm_eq_of_distribution_eq (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g ν) (h : ∀ t > T, distribution f t μ = distribution g t ν)
    (hT : ∀ t > T, distribution f t μ ≠ ∞) {G : ℝ≥0∞ → ℝ≥0∞} (hG : Measurable G)
    (hGT : ∀ s ≤ T, G s = 0) :
    ∫⁻ x, G ‖f x‖ₑ ∂μ = ∫⁻ y, G ‖g y‖ₑ ∂ν := by
  have hsupp : G.support ⊆ Ioi T := fun s hs ↦ lt_of_not_ge fun h ↦ hs (hGT s h)
  rw [← lintegral_map' hG.aemeasurable hf.enorm, ← lintegral_map' hG.aemeasurable hg.enorm,
    ← setLIntegral_eq_of_support_subset hsupp,
    restrict_Ioi_map_enorm_eq_of_distribution_eq hf hg h hT, setLIntegral_eq_of_support_subset hsupp]

end MeasureTheory
