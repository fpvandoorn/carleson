module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Basic

/-!
# Scalar multiplication and the Lorentz seminorm

This file contains the behaviour of `eLorentzNorm` under scalar multiplication, analogous to
`Mathlib.MeasureTheory.Function.LpSeminorm.SMul`.

## Main results

* `eLorentzNorm_const_smul`: `eLorentzNorm (c • f) p q μ = ‖c‖ₑ * eLorentzNorm f p q μ` for
  scalars in a normed division ring acting isometrically.
* `eLorentzNorm_const_smul_le`: the corresponding inequality for bounded scalar actions.
* `eLorentzNorm_const_smul_nnreal`: the corresponding equality for `ℝ≥0` acting on an enormed
  monoid.
* `MemLorentz.const_smul`, `MemLorentz.const_mul`, `MemLorentz.const_smul_nnreal`.
-/

-- Upstreaming status: ready, modulo the upstreaming of `LorentzSeminorm.Basic`

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal

variable {α ε ε' F : Type*} {m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α}
  [NormedAddCommGroup F]

namespace MeasureTheory

section Scaling

variable [ENorm ε] [ENorm ε']

/-- If the distribution functions of `f` and `g` are related by `d_g(t) = d_f(t / c)`, then
`eLorentzNorm' g p q μ = c * eLorentzNorm' f p q μ`. -/
lemma eLorentzNorm'_eq_mul_of_distribution_eq {f : α → ε} {g : α → ε'} {c : ℝ≥0} (hc : c ≠ 0)
    (h : ∀ t, distribution g t μ = distribution f (t / c) μ) :
    eLorentzNorm' g p q μ = c * eLorentzNorm' f p q μ := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  have hfun : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution g t μ ^ p⁻¹.toReal)
      = (c : ℝ≥0∞) • fun t : ℝ≥0 ↦
        ((c⁻¹ * t : ℝ≥0) : ℝ≥0∞) * distribution f ((c⁻¹ * t : ℝ≥0) : ℝ≥0∞) μ ^ p⁻¹.toReal := by
    ext t
    rw [Pi.smul_apply, smul_eq_mul, h, ENNReal.coe_mul, ENNReal.coe_inv hc, ← mul_assoc,
      ← mul_assoc, ENNReal.mul_inv_cancel hc' ENNReal.coe_ne_top, one_mul,
      ENNReal.div_eq_inv_mul]
  rw [eLorentzNorm', eLorentzNorm', hfun, eLpNorm_const_smul'' ENNReal.coe_ne_top,
    eLpNorm_withDensity_scale_constant'
      (f := fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t μ ^ p⁻¹.toReal) (by fun_prop)
      (inv_ne_zero hc), mul_left_comm]

/-- If `‖g x‖ₑ = c * ‖f x‖ₑ` for all `x` and some `c ≠ 0`, then
`eLorentzNorm g p q μ = c * eLorentzNorm f p q μ`. -/
lemma eLorentzNorm_eq_mul_of_enorm_eq_mul [TopologicalSpace ε] [TopologicalSpace ε']
    {f : α → ε} {g : α → ε'} {c : ℝ≥0} (hc : c ≠ 0) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ x, ‖g x‖ₑ = c * ‖f x‖ₑ) :
    eLorentzNorm g p q μ = c * eLorentzNorm f p q μ := by
  have hc' : (c : ℝ≥0∞) ≠ 0 := by simpa using hc
  have hd (t : ℝ≥0∞) : distribution g t μ = distribution f (t / c) μ := by
    simp only [distribution, hfg]
    congr with x
    rw [ENNReal.div_lt_iff (.inl hc') (.inl ENNReal.coe_ne_top), mul_comm]
  have hess : eLpNormEssSup g μ = c * eLpNormEssSup f μ := by
    simp_rw [eLpNormEssSup_eq_essSup_enorm, hfg]
    exact ENNReal.essSup_const_mul
  by_cases p_zero : p = 0
  · simp [p_zero, hf, hg]
  by_cases p_top : p = ∞
  · simp only [eLorentzNorm, hf, hg, p_top, hess, ↓reduceIte, ENNReal.top_ne_zero]
    split_ifs <;> ring
  rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf, eLorentzNorm_eq_eLorentzNorm' p_zero p_top hg,
    eLorentzNorm'_eq_mul_of_distribution_eq hc hd]

end Scaling

section IsBoundedSMul

variable {𝕜 : Type*} [NormedRing 𝕜] [MulActionWithZero 𝕜 F] [IsBoundedSMul 𝕜 F] {c : 𝕜}
  {f : α → F}

theorem eLorentzNorm_const_smul_le : eLorentzNorm (c • f) p q μ ≤ ‖c‖ₑ * eLorentzNorm f p q μ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have hc' : ‖c‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hc
  by_cases hf : AEStronglyMeasurable f μ; swap
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (by simpa [enorm_eq_nnnorm] using hc')]
    exact le_top
  calc eLorentzNorm (c • f) p q μ
    _ ≤ eLorentzNorm (fun x ↦ (‖c‖₊ : ℝ≥0∞) * ‖f x‖ₑ) p q μ :=
      eLorentzNorm_mono_enorm (hf.const_smul c) fun x ↦ by
        simpa [enorm_eq_nnnorm] using enorm_smul_le (r := c) (x := f x)
    _ = ‖c‖ₑ * eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ := by
      rw [enorm_eq_nnnorm]
      exact eLorentzNorm_eq_mul_of_enorm_eq_mul hc' hf.enorm.aestronglyMeasurable
        (hf.enorm.const_mul _).aestronglyMeasurable fun x ↦ by simp
    _ = ‖c‖ₑ * eLorentzNorm f p q μ := by rw [eLorentzNorm_enorm _ hf]

theorem MemLorentz.const_smul (hf : MemLorentz f p q μ) (c : 𝕜) : MemLorentz (c • f) p q μ :=
  eLorentzNorm_const_smul_le.trans_lt (ENNReal.mul_lt_top enorm_lt_top hf)

theorem MemLorentz.const_mul {f : α → 𝕜} (hf : MemLorentz f p q μ) (c : 𝕜) :
    MemLorentz (fun x ↦ c * f x) p q μ :=
  hf.const_smul c

end IsBoundedSMul

section NormSMulClass

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]

theorem eLorentzNorm_const_smul (c : 𝕜) (f : α → F) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (c • f) p q μ = ‖c‖ₑ * eLorentzNorm f p q μ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  have hc' : ‖c‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr hc
  by_cases hf : AEStronglyMeasurable f μ; swap
  · have hcf : ¬ AEStronglyMeasurable (c • f) μ := fun h ↦
      hf (by simpa [inv_smul_smul₀ hc] using h.const_smul c⁻¹)
    rw [eLorentzNorm_of_not_aestronglyMeasurable hf, eLorentzNorm_of_not_aestronglyMeasurable hcf,
      ENNReal.mul_top (by simpa [enorm_eq_nnnorm] using hc')]
  rw [enorm_eq_nnnorm]
  exact eLorentzNorm_eq_mul_of_enorm_eq_mul hc' hf (hf.const_smul c) fun x ↦ by
    simp [enorm_eq_nnnorm, nnnorm_smul]

end NormSMulClass

section NNReal

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] [MulActionWithZero ℝ≥0 ε]
  [ContinuousConstSMul ℝ≥0 ε] [ENormSMulClass ℝ≥0 ε] {f : α → ε}

theorem eLorentzNorm_const_smul_nnreal {c : ℝ≥0} :
    eLorentzNorm (c • f) p q μ = ‖c‖ₑ * eLorentzNorm f p q μ := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  by_cases hf : AEStronglyMeasurable f μ; swap
  · have hcf : ¬ AEStronglyMeasurable (c • f) μ := by
      rwa [aestronglyMeasurable_const_smul_iff₀ hc (f := f)]
    rw [eLorentzNorm_of_not_aestronglyMeasurable hf, eLorentzNorm_of_not_aestronglyMeasurable hcf,
      ENNReal.mul_top (by simpa using hc)]
  exact eLorentzNorm_eq_mul_of_enorm_eq_mul hc hf (hf.const_smul c) fun x ↦ by
    simp [enorm_smul]

theorem MemLorentz.const_smul_nnreal (hf : MemLorentz f p q μ) (c : ℝ≥0) :
    MemLorentz (c • f) p q μ := by
  rw [memLorentz_iff, eLorentzNorm_const_smul_nnreal]
  exact ENNReal.mul_lt_top enorm_lt_top hf

end NNReal

end MeasureTheory
