module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Mathlib.Probability.IdentDistrib

/-! # Additions to `Mathlib.Probability.IdentDistrib`

Upstreaming status: ready; belongs next to `IdentDistrib.eLpNorm_eq`.
-/

@[expose] public section

open MeasureTheory ENNReal

namespace ProbabilityTheory.IdentDistrib

variable {α β ε : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [MeasurableSpace ε]
  [TopologicalSpace ε] [ContinuousENorm ε] [OpensMeasurableSpace ε]
  {μ : Measure α} {ν : Measure β} {f : α → ε} {g : β → ε}

theorem distribution_eq (h : IdentDistrib f g μ ν) (t : ℝ≥0∞) :
    distribution f t μ = distribution g t ν :=
  h.measure_mem_eq (measurableSet_lt measurable_const continuous_enorm.measurable)

end ProbabilityTheory.IdentDistrib
