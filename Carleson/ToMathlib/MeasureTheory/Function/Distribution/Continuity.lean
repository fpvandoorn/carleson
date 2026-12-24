module

public import Carleson.ToMathlib.Data.Set.Lattice.Order
public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Carleson.ToMathlib.MeasureTheory.Measure.Continuity

/-!
# Continuity of the distribution function

The distribution function `t ↦ distribution f t μ` is right-continuous
(`continuousWithinAt_distribution`): as `t` decreases to `t₀`, the superlevel sets
`{x | t < ‖f x‖ₑ}` increase to `{x | t₀ < ‖f x‖ₑ}`.

As `t → ∞`, the distribution function tends to the measure of `{x | ‖f x‖ₑ = ∞}`, provided it is
finite at some finite threshold (`tendsto_distribution_nhdsLT_top`,
`tendsto_distribution_nnreal_atTop`). Since
`distribution f ∞ μ = 0`, it is continuous at `∞` if and only if `‖f‖ₑ < ∞` almost everywhere
(`continuousAt_distribution_top_iff`).

Both limits are instances of continuity of measures along one-sided neighborhoods
(`tendsto_measure_biUnion_gt`, `tendsto_measure_biInter_lt`).
-/

@[expose] public section

noncomputable section

open NNReal ENNReal Set Filter Topology

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α}

section ENorm

variable [ENorm ε] {f : α → ε}

/-- The distribution function is right-continuous. -/
lemma continuousWithinAt_distribution (t : ℝ≥0∞) :
    ContinuousWithinAt (distribution f · μ) (Ioi t) t := by
  rw [ContinuousWithinAt, distribution, ← biUnion_gt_setOf_lt]
  exact tendsto_measure_biUnion_gt fun _ _ _ h ↦ antitone_setOf_lt_enorm h

/-- The distribution function turns infima into suprema. -/
lemma distribution_sInf (S : Set ℝ≥0∞) :
    distribution f (sInf S) μ = ⨆ s ∈ S, distribution f s μ := by
  refine le_antisymm ?_ (iSup₂_le fun s hs ↦ distribution_mono_right (sInf_le hs))
  rcases eq_or_ne (sInf S) ∞ with h | h
  · simp [h]
  have : (𝓝[>] sInf S).NeBot := nhdsGT_neBot_of_exists_gt ⟨∞, h.lt_top⟩
  refine le_of_tendsto (continuousWithinAt_distribution (sInf S)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : sInf S < s)
  obtain ⟨s', hs', hs's⟩ := sInf_lt_iff.mp hs
  exact (distribution_mono_right hs's.le).trans (le_iSup₂_of_le s' hs' le_rfl)

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

/-- If the distribution function of `f` is finite at some `t < ∞`, then it tends to the measure of
`{x | ‖f x‖ₑ = ∞}` as `t` tends to `∞` from below. -/
lemma tendsto_distribution_nhdsLT_top (hf : AEStronglyMeasurable f μ)
    (h : ∃ t ≠ ∞, distribution f t μ ≠ ∞) :
    Tendsto (distribution f · μ) (𝓝[<] ∞) (𝓝 (μ {x | ‖f x‖ₑ = ∞})) := by
  obtain ⟨t, ht, h⟩ := h
  simp_rw [← top_le_iff, ← biInter_lt_setOf_lt]
  exact tendsto_measure_biInter_lt (fun _ _ ↦ nullMeasurableSet_lt_enorm hf)
    (fun _ _ _ h ↦ antitone_setOf_lt_enorm h) ⟨t, ht.lt_top, h⟩

/-- If the distribution function of `f` is finite at some `t : ℝ≥0`, then it tends to the measure
of `{x | ‖f x‖ₑ = ∞}` as `t → ∞`. -/
lemma tendsto_distribution_nnreal_atTop (hf : AEStronglyMeasurable f μ)
    (h : ∃ t : ℝ≥0, distribution f t μ ≠ ∞) :
    Tendsto (fun t : ℝ≥0 ↦ distribution f t μ) atTop (𝓝 (μ {x | ‖f x‖ₑ = ∞})) := by
  obtain ⟨t, h⟩ := h
  exact (tendsto_distribution_nhdsLT_top hf ⟨t, coe_ne_top, h⟩).comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_coe_nhds_top.mpr tendsto_id, .of_forall fun _ ↦ coe_lt_top⟩)

/-- Since `distribution f ∞ μ = 0`, the distribution function is continuous at `∞` if and only
if `‖f‖ₑ < ∞` almost everywhere (provided it is finite at some `t < ∞`). -/
lemma continuousAt_distribution_top_iff (hf : AEStronglyMeasurable f μ)
    (h : ∃ t ≠ ∞, distribution f t μ ≠ ∞) :
    ContinuousAt (distribution f · μ) ∞ ↔ ∀ᵐ x ∂μ, ‖f x‖ₑ ≠ ∞ := by
  have : (𝓝[<] (∞ : ℝ≥0∞)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_top⟩
  rw [← continuousWithinAt_univ, ← Iic_top, ← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt,
    distribution_top, ae_iff]
  simp only [ne_eq, not_not]
  exact ⟨fun h' ↦ tendsto_nhds_unique (tendsto_distribution_nhdsLT_top hf h) h',
    fun h' ↦ h' ▸ tendsto_distribution_nhdsLT_top hf h⟩

end ContinuousENorm

end MeasureTheory
