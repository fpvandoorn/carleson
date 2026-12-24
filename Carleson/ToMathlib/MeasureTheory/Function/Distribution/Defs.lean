module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# The distribution function

The distribution function of a function `f : α → ε` with respect to a measure `μ` is
`t ↦ μ {x | t < ‖f x‖ₑ}`, for thresholds `t : ℝ≥0∞`. It underlies the layer cake representation,
weak `L^p` spaces, Lorentz spaces and real interpolation.

## Main definitions

* `MeasureTheory.distribution f t μ`: the distribution function `μ {x | t < ‖f x‖ₑ}`.

## Main results

* `MeasureTheory.antitone_distribution`, `MeasureTheory.measurable_distribution`: the distribution
  function is antitone, hence measurable, in the threshold.

Further properties are in `Distribution.Basic`, right-continuity is in `Distribution.Continuity`,
the Chebyshev–Markov inequalities are in `Distribution.ChebyshevMarkov`, and equimeasurability of
functions with the same distribution function is in `Distribution.Equimeasurable`.

## References

* G. B. Folland, *Real Analysis. Modern Techniques and Their Applications*, Section 6.3.
-/

-- Upstreaming status: all of this should go into mathlib, eventually.
-- Some enorm lemmas require some mathlib refactoring first, so they can be unified with their
-- analogue in current mathlib. Such refactorings include (1) adding a Weak(Pseudo)EMetricSpace
-- class, (2) generalising all lemmas about enorms and • to this setting.

@[expose] public section

noncomputable section

open ENNReal

namespace MeasureTheory

variable {α β ε : Type*} {m : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {t s : ℝ≥0∞}

section ENorm

variable [ENorm ε] {f : α → ε}

--TODO: make protected def in MeasureTheory.Measure !, reorder arguments?
/-- The distribution function `t ↦ μ {x | t < ‖f x‖ₑ}` of a function `f`. -/
def distribution (f : α → ε) (t : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  μ {x | t < ‖f x‖ₑ}

@[simp]
lemma distribution_top (f : α → ε) (μ : Measure α) : distribution f ∞ μ = 0 := by
  simp [distribution]

/-- The superlevel sets `{x | t < ‖f x‖ₑ}` decrease as `t` increases. -/
lemma antitone_setOf_lt_enorm : Antitone fun t : ℝ≥0∞ ↦ {x | t < ‖f x‖ₑ} :=
  fun _ _ h _ hx ↦ h.trans_lt hx

@[gcongr]
lemma distribution_mono_right (h : t ≤ s) : distribution f s μ ≤ distribution f t μ :=
  measure_mono fun _ a ↦ lt_of_le_of_lt h a

lemma antitone_distribution : Antitone (fun t ↦ distribution f t μ) :=
  fun _ _ h ↦ distribution_mono_right h

@[fun_prop]
lemma measurable_distribution : Measurable (fun t ↦ distribution f t μ) :=
  antitone_distribution.measurable

@[fun_prop]
lemma _root_.Measurable.distribution {g : β → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun y : β ↦ distribution f (g y) μ) := by
  fun_prop

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

@[measurability]
lemma nullMeasurableSet_lt_enorm (hf : AEStronglyMeasurable f μ) :
    NullMeasurableSet {x | t < ‖f x‖ₑ} μ :=
  nullMeasurableSet_lt aemeasurable_const hf.enorm

@[measurability]
lemma measurableSet_lt_enorm [MeasurableSpace ε] [OpensMeasurableSpace ε]
    (hf : Measurable f) : MeasurableSet {x | t < ‖f x‖ₑ} :=
  measurableSet_lt measurable_const hf.enorm

end ContinuousENorm

end MeasureTheory
