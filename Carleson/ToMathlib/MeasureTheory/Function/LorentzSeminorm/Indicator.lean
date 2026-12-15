module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Basic

/-!
# The Lorentz seminorm and indicator functions

This file contains results about the Lorentz seminorm of indicator functions, analogous to
`Mathlib.MeasureTheory.Function.LpSeminorm.Indicator`.

## Main results

* `eLorentzNorm_indicator_const`, `eLorentzNorm_indicator_const'`: the Lorentz seminorm of
  `s.indicator fun _ ↦ a` is `‖a‖ₑ * (p / q) ^ (1 / q) * μ s ^ (1 / p)`.
* `eLorentzNorm_indicator_eq_eLorentzNorm_restrict`, `memLorentz_indicator_iff_restrict`
* `eLorentzNorm_indicator_le`, `MemLorentz.indicator`, `memLorentz_indicator_const`
-/

-- Upstreaming status: ready, modulo the upstreaming of `LorentzSeminorm.Basic`

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal

variable {α ε E : Type*} {m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α}
  [NormedAddCommGroup E]

namespace MeasureTheory

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] {a : ε} {s : Set α}

lemma eLorentzNorm'_indicator_const (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) :
    eLorentzNorm' (s.indicator fun _ ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ (1 / q.toReal) * μ s ^ (1 / p.toReal) :=
  eLorentzNorm'_of_distribution_eq_indicator (fun _ ↦ distribution_indicator_const) p_ne_zero
    p_ne_top q_ne_zero

lemma eLorentzNorm'_indicator_const_exponent_one_right (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm' (s.indicator fun _ ↦ a) p 1 μ = p * (‖a‖ₑ * μ s ^ p⁻¹.toReal) := by
  rw [eLorentzNorm'_indicator_const p_ne_zero p_ne_top one_ne_zero]
  simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one, one_div, ENNReal.toReal_inv]
  ring

lemma eLorentzNorm_indicator_const (hs : NullMeasurableSet s μ) (p_ne_zero : p ≠ 0)
    (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ (1 / q.toReal) * μ s ^ (1 / p.toReal) := by
  rw [eLorentzNorm_eq_eLorentzNorm' p_ne_zero p_ne_top (aestronglyMeasurable_const.indicator₀ hs)]
  exact eLorentzNorm'_indicator_const p_ne_zero p_ne_top q_ne_zero

lemma eLorentzNorm_indicator_const' (hs : NullMeasurableSet s μ) (hμs : μ s ≠ 0)
    (p_ne_zero : p ≠ 0) (q_ne_zero : q ≠ 0) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = ‖a‖ₑ * (p / q) ^ (1 / q.toReal) * μ s ^ (1 / p.toReal) := by
  rcases eq_or_ne p ∞ with rfl | p_ne_top
  swap
  · exact eLorentzNorm_indicator_const hs p_ne_zero p_ne_top q_ne_zero
  have hf : AEStronglyMeasurable (s.indicator fun _ ↦ a) μ :=
    aestronglyMeasurable_const.indicator₀ hs
  rcases eq_or_ne q ∞ with rfl | q_ne_top
  · simp [hf, eLpNormEssSup_indicator_const_eq s a hμs]
  have hq : 0 < 1 / q.toReal := by simp [ENNReal.toReal_pos q_ne_zero q_ne_top]
  simp only [eLorentzNorm, hf, ↓reduceIte, ENNReal.top_ne_zero, q_ne_zero, q_ne_top,
    eLpNormEssSup_indicator_const_eq s a hμs, ENNReal.top_div_of_ne_top q_ne_top,
    ENNReal.top_rpow_of_pos hq, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
  rw [mul_comm]

/-- The Lorentz seminorm of `s.indicator fun _ ↦ a`, for all exponents `p` and `q`. -/
lemma eLorentzNorm_indicator_const_eq_ite (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      = if p = 0 ∨ q = 0 ∨ μ s = 0 then 0
        else ‖a‖ₑ * (p / q) ^ (1 / q.toReal) * μ s ^ (1 / p.toReal) := by
  have hf : AEStronglyMeasurable (s.indicator fun _ ↦ a) μ :=
    aestronglyMeasurable_const.indicator₀ hs
  split_ifs with h
  · rcases h with rfl | rfl | h
    · simp [hf]
    · simp [hf]
    · exact eLorentzNorm_eq_zero_of_ae_zero (indicator_meas_zero h)
  · push Not at h
    exact eLorentzNorm_indicator_const' hs h.2.2 h.1 h.2.1

lemma eLorentzNorm_indicator_const_le (p q : ℝ≥0∞) (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator fun _ ↦ a) p q μ
      ≤ ‖a‖ₑ * (p / q) ^ (1 / q.toReal) * μ s ^ (1 / p.toReal) := by
  rw [eLorentzNorm_indicator_const_eq_ite hs]
  split_ifs
  · exact zero_le
  · exact le_rfl

lemma eLorentzNorm_indicator_eq_eLorentzNorm_restrict {f : α → ε} (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator f) p q μ = eLorentzNorm f p q (μ.restrict s) := by
  refine eLorentzNorm_congr_distribution (aestronglyMeasurable_indicator_iff₀ hs) fun t ↦ ?_
  exact distribution_indicator_eq_restrict hs

lemma eLorentzNorm_indicator_le (f : α → ε) (hs : NullMeasurableSet s μ) :
    eLorentzNorm (s.indicator f) p q μ ≤ eLorentzNorm f p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · apply eLorentzNorm_mono_enorm (hf.indicator₀ hs)
    simp_rw [enorm_indicator_eq_indicator_enorm]
    exact s.indicator_le_self _
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf]
    exact le_top

lemma MemLorentz.indicator {f : α → ε} (hs : NullMeasurableSet s μ) (hf : MemLorentz f p q μ) :
    MemLorentz (s.indicator f) p q μ :=
  (eLorentzNorm_indicator_le f hs).trans_lt hf

lemma memLorentz_indicator_iff_restrict {f : α → ε} (hs : NullMeasurableSet s μ) :
    MemLorentz (s.indicator f) p q μ ↔ MemLorentz f p q (μ.restrict s) := by
  rw [memLorentz_iff, memLorentz_iff, eLorentzNorm_indicator_eq_eLorentzNorm_restrict hs]

lemma memLorentz_indicator_const (hs : NullMeasurableSet s μ) (c : E)
    (hμsc : c = 0 ∨ μ s ≠ ∞) (p_ne_top : p ≠ ∞) :
    MemLorentz (s.indicator fun _ ↦ c) p q μ := by
  rw [memLorentz_indicator_iff_restrict hs]
  obtain rfl | hμ := hμsc
  · exact MemLorentz.fun_zero
  · have := Fact.mk hμ.lt_top
    exact memLorentz_const c p_ne_top

end MeasureTheory
