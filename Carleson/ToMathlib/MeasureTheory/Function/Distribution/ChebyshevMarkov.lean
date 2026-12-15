module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Chebyshev–Markov inequalities for the distribution function

Markov's inequality `t * distribution f t μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ` (`mul_distribution_le_lintegral`),
its `L^p` version (`distribution_le_mul_pow_eLpNorm_enorm`), and the resulting finiteness of the
distribution function of `L^p` and integrable functions at positive thresholds.
-/

@[expose] public section

noncomputable section

open ENNReal

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α} {p t : ℝ≥0∞}
  [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

lemma distribution_le_mul_pow_eLpNorm_enorm (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ⊤)
    (ht : t ≠ 0) (hmeas_top : t = ⊤ → μ {x | ‖f x‖ₑ = ⊤} = 0) :
    distribution f t μ ≤ t⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal := by
  apply (meas_ge_le_mul_pow_eLpNorm_enorm μ hp_ne_zero hp_ne_top ht hmeas_top).trans'
  rw [distribution]
  gcongr with x
  grind

/-- A function in `L^p` for `0 < p < ∞` has finite distribution function at every `t > 0`,
by the Chebyshev–Markov inequality. -/
lemma MemLp.distribution_lt_top (hf : MemLp f p μ) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (ht : t ≠ 0) : distribution f t μ < ∞ := by
  by_cases ht_top : t = ∞
  · simp [ht_top]
  exact (measure_mono fun _ ↦ le_of_lt (α := ℝ≥0∞)).trans_lt
    (hf.meas_ge_lt_top'_enorm hp_ne_zero hp_ne_top ht (by simp [ht_top]))

/-- An integrable function has finite distribution function at every `t > 0`. -/
lemma Integrable.distribution_lt_top (hf : Integrable f μ) (ht : t ≠ 0) :
    distribution f t μ < ∞ :=
  (memLp_one_iff_integrable.mpr hf).distribution_lt_top one_ne_zero one_ne_top ht

/-- **Markov's inequality** for the distribution function. -/
lemma mul_distribution_le_lintegral [MeasurableSpace ε] [OpensMeasurableSpace ε]
    (hf : AEMeasurable f μ) (t : ℝ≥0∞) : t * distribution f t μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
  (mul_le_mul_right (measure_mono fun _ ↦ le_of_lt (α := ℝ≥0∞)) t).trans
    (mul_meas_ge_le_lintegral₀ hf.enorm t)

lemma distribution_le_lintegral_div [MeasurableSpace ε] [OpensMeasurableSpace ε]
    (hf : AEMeasurable f μ) (ht : t ≠ 0) : distribution f t μ ≤ (∫⁻ x, ‖f x‖ₑ ∂μ) / t := by
  by_cases ht_top : t = ∞
  · simp [ht_top]
  rw [ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht_top), mul_comm]
  exact mul_distribution_le_lintegral hf t

end MeasureTheory
