module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Basic

/-!
# Lorentz seminorm with respect to the trimmed measure

The Lorentz seminorm of a function which is strongly measurable with respect to a sub-σ-algebra
does not change when the measure is trimmed, analogous to
`Mathlib.MeasureTheory.Function.LpSeminorm.Trim`.
-/

-- Upstreaming status: ready, modulo the upstreaming of `LorentzSeminorm.Basic`

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal

variable {α ε : Type*} {m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α}

namespace MeasureTheory

section Trim

variable [TopologicalSpace ε] [ContinuousENorm ε] {m : MeasurableSpace α}

theorem eLorentzNorm_trim (hm : m ≤ m0) {f : α → ε} (hf : StronglyMeasurable[m] f) :
    eLorentzNorm f p q (μ.trim hm) = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_distribution
    ⟨fun _ ↦ (hf.mono hm).aestronglyMeasurable, fun _ ↦ hf.aestronglyMeasurable⟩
    fun _ ↦ distribution_trim hm hf

theorem eLorentzNorm_trim_ae (hm : m ≤ m0) {f : α → ε}
    (hf : AEStronglyMeasurable[m] f (μ.trim hm)) :
    eLorentzNorm f p q (μ.trim hm) = eLorentzNorm f p q μ := by
  rw [eLorentzNorm_congr_ae hf.ae_eq_mk, eLorentzNorm_congr_ae (ae_eq_of_ae_eq_trim hf.ae_eq_mk),
    eLorentzNorm_trim hm hf.stronglyMeasurable_mk]

theorem memLorentz_of_memLorentz_trim (hm : m ≤ m0) {f : α → ε}
    (hf : MemLorentz f p q (μ.trim hm)) :
    MemLorentz f p q μ :=
  (le_of_eq (eLorentzNorm_trim_ae hm hf.aestronglyMeasurable).symm).trans_lt hf

end Trim

end MeasureTheory
