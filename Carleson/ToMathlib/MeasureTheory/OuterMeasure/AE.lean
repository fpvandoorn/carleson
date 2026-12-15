module

public import Mathlib.MeasureTheory.OuterMeasure.AE

@[expose] public section

/-! # Additions to `Mathlib.MeasureTheory.OuterMeasure.AE`

Upstreaming status: ready.
-/

open scoped ENNReal

namespace MeasureTheory

variable {α F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α] {μ : F}

lemma measure_mono_ae' {A B : Set α} (h : μ (B \ A) = 0) : μ B ≤ μ A :=
  measure_mono_ae (ae_le_set.mpr h)

end MeasureTheory
