module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

@[expose] public section

noncomputable section

open NNReal ENNReal NormedSpace MeasureTheory Set Filter Topology Function

namespace MeasureTheory

variable {α α' ε ε₁ ε₂ ε₃ 𝕜 E E₁ E₂ E₃ : Type*} {m : MeasurableSpace α} {m : MeasurableSpace α'}
  {p p' q : ℝ≥0∞} {c : ℝ≥0∞}
  {μ : Measure α} {ν : Measure α'} [NontriviallyNormedField 𝕜]
  {t s x y : ℝ≥0∞} {T : (α → ε₁) → (α' → ε₂)}

lemma distribution_le_mul_pow_eLpNorm_enorm {ε' : Type*} [TopologicalSpace ε'] [ContinuousENorm ε']
  {p : ENNReal} (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ⊤) {f : α → ε'} {ε : ENNReal} (hε : ε ≠ 0)
  (hmeas_top : ε = ⊤ → μ {x | ‖f x‖ₑ = ⊤} = 0) :
    distribution f ε μ  ≤ ε⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal := by
  apply (meas_ge_le_mul_pow_eLpNorm_enorm μ hp_ne_zero hp_ne_top hε hmeas_top).trans'
  unfold distribution
  gcongr with x
  grind

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

/-- A function in `L^p` for `0 < p < ∞` has finite distribution function at every `t > 0`,
by the Chebyshev–Markov inequality. -/
lemma distribution_lt_top (hf : MemLp f p μ) (p_pos : 0 < p) (p_ne_top : p ≠ ∞)
    {t : ℝ≥0} (ht : 0 < t) :
    distribution f t μ < ∞ := calc
  _ ≤ μ {x | (t : ℝ≥0∞) ≤ ‖f x‖ₑ} := by
    unfold distribution
    gcongr
    exact le_of_lt
  _ ≤ (t : ℝ≥0∞)⁻¹ ^ p.toReal * eLpNorm f p μ ^ p.toReal :=
    meas_ge_le_mul_pow_eLpNorm_enorm μ p_pos.ne' p_ne_top (by simpa using ht.ne') (by simp)
  _ < ∞ := by finiteness

end ContinuousENorm

section ContinuousENormExtra

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

lemma distribution_le [MeasurableSpace ε] [OpensMeasurableSpace ε]
    {c : ℝ≥0∞} (hc : c ≠ 0) {μ : Measure α} (hf : AEMeasurable f μ) :
    distribution f c μ ≤ c⁻¹ * (∫⁻ y, ‖f y‖ₑ ∂μ) := by
  by_cases hc_top : c = ⊤
  · simp [hc_top]
  apply (mul_le_iff_le_inv hc hc_top).mp
  simp_rw [distribution, ← setLIntegral_one, ← lintegral_const_mul' _ _ hc_top, mul_one]
  refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral _ _)
  apply ae_restrict_mem₀ _ |>.mono
  · grind
  · exact hf.enorm.nullMeasurableSet_preimage measurableSet_Ioi

end ContinuousENormExtra

end MeasureTheory
