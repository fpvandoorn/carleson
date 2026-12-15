module

public import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Continuity of measures along one-sided neighborhoods

Mathlib has `tendsto_measure_biInter_gt`: for a family of sets `s` that is monotone on `Ioi a`,
`μ (s r)` tends to `μ (⋂ r > a, s r)` as `r` tends to `a` from the right. This file adds the
analogous statements for unions from the right (`tendsto_measure_biUnion_gt`) and intersections
from the left (`tendsto_measure_biInter_lt`).
-/

public section

open Set Filter ENNReal Topology

namespace MeasureTheory

variable {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α} {s : ι → Set α}
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι] {a : ι}

/-- Continuity from below along `𝓝[>] a`: the measure of the union of a family of
(not necessarily measurable) sets that is antitone on `Ioi a` is the limit of the measures as
`r` tends to `a` from the right. -/
theorem tendsto_measure_biUnion_gt (hm : ∀ i j, a < i → i ≤ j → s j ⊆ s i) :
    Tendsto (μ ∘ s) (𝓝[>] a) (𝓝 (μ (⋃ r > a, s r))) := by
  by_cases ha : Order.IsPredPrelimit a
  · have : (atBot : Filter (Ioi a)).IsCountablyGenerated := by
      rw [← comap_coe_Ioi_nhdsGT a ha]
      infer_instance
    simp_rw [← map_coe_Ioi_atBot a ha, tendsto_map'_iff, ← mem_Ioi, biUnion_eq_iUnion]
    exact tendsto_measure_iUnion_atBot fun i j h ↦ hm i j i.2 h
  · rw [Order.not_isPredPrelimit_iff] at ha
    rcases ha with ⟨b, hab⟩
    simp [hab.nhdsGT]

/-- Continuity from above along `𝓝[<] a`: the measure of the intersection of a family of
measurable sets that is antitone on `Iio a` is the limit of the measures as `r` tends to `a` from
the left, provided one of them has finite measure. -/
theorem tendsto_measure_biInter_lt (hs : ∀ r < a, NullMeasurableSet (s r) μ)
    (hm : ∀ i j, j < a → i ≤ j → s j ⊆ s i) (hf : ∃ r < a, μ (s r) ≠ ∞) :
    Tendsto (μ ∘ s) (𝓝[<] a) (𝓝 (μ (⋂ r < a, s r))) :=
  tendsto_measure_biInter_gt (ι := ιᵒᵈ) hs (fun i j hi hij ↦ hm j i hi hij) hf

end MeasureTheory
