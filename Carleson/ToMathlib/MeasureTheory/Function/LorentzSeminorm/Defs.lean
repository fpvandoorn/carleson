module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Continuity
public import Carleson.ToMathlib.MeasureTheory.Function.LpNorm.Misc
public import Carleson.ToMathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Carleson.ToMathlib.Topology.ContinuousOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

-- Upstreaming status: mostly ready but things should be more closely aligned with mathlib Lp spaces

/-!
# Lorentz seminorms

This file defines the Lorentz seminorm `eLorentzNorm f p q μ`, a two-parameter generalization of
the `ℒp` seminorm `eLpNorm f p μ`, and the property `MemLorentz f p q μ` of having finite Lorentz
seminorm.

## Main definitions

* `MeasureTheory.eLorentzNorm' f p q μ`: the Lorentz seminorm for `0 < p < ∞`, defined via the
  distribution function `d_f(t) = μ {x | t < ‖f x‖ₑ}` as
  `p ^ (1 / q) * ‖t ↦ t * d_f(t) ^ (1 / p)‖_{L^q((0, ∞), dt / t)}`.
  This is an auxiliary definition: results should be stated for `eLorentzNorm`.
* `MeasureTheory.eLorentzNorm f p q μ`: the Lorentz seminorm for all `p q : ℝ≥0∞`. It equals
  `eLorentzNorm' f p q μ` for `0 < p < ∞`, `0` for `p = 0` or `q = 0`, and `eLpNormEssSup f μ` for
  `p = q = ∞`. For `p = ∞` and `0 < q < ∞`, it is `∞ * eLpNormEssSup f μ`, i.e. `L^{∞,q} = {0}`.
  For functions which are not almost everywhere strongly measurable, it is defined to be `∞`.
* `MeasureTheory.MemLorentz f p q μ`: the property that `eLorentzNorm f p q μ < ∞`. This implies
  that `f` is almost everywhere strongly measurable.

## Implementation notes

The factor `p ^ (1 / q)` is chosen such that `eLorentzNorm f p p μ = eLpNorm f p μ`
(see `MeasureTheory.eLorentzNorm_eq_eLpNorm`).

## References

* https://doi.org/10.1007/978-3-319-30034-4, Chapter 6
* L. Grafakos, *Classical Fourier analysis*, Section 1.4
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

variable {α ε ε' : Type*} {m m0 : MeasurableSpace α} {p q : ℝ≥0∞} [ENorm ε] [ENorm ε']

namespace MeasureTheory

section Lorentz

/-- The Lorentz seminorm of a function, for `0 < p < ∞`:
`p ^ (1 / q) * ‖t ↦ t * d_f(t) ^ (1 / p)‖_{L^q((0, ∞), dt / t)}`, where `d_f` is the distribution
function of `f`. This is an auxiliary definition; use `eLorentzNorm` instead. -/
def eLorentzNorm' (f : α → ε) (p : ℝ≥0∞) (q : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  p ^ q⁻¹.toReal * eLpNorm (fun (t : ℝ≥0) ↦ t * distribution f t μ ^ p⁻¹.toReal) q
    (volume.withDensity (fun (t : ℝ≥0) ↦ t⁻¹))

@[simp]
lemma eLorentzNorm'_exponent_zero_right {f : α → ε} {μ : Measure α} :
    eLorentzNorm' f p 0 μ = 0 := by
  rw [eLorentzNorm', eLpNorm_exponent_zero, mul_zero]
  fun_prop

lemma eLorentzNorm'_exponent_one_right {_ : MeasurableSpace α} {f : α → ε}
    {μ : Measure α} :
    eLorentzNorm' f p 1 μ = p * ∫⁻ (t : ℝ≥0), distribution f t μ ^ p.toReal⁻¹ := by
  rw [eLorentzNorm']
  simp only [inv_one, ENNReal.toReal_one, ENNReal.rpow_one, ENNReal.toReal_inv]
  congr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (by fun_prop)]
  rw [lintegral_withDensity_eq_lintegral_mul₀' (by fun_prop) (by fun_prop)]
  simp only [enorm_eq_self, ENNReal.toReal_one, ENNReal.rpow_one, Pi.mul_apply, ne_eq, one_ne_zero,
    not_false_eq_true, div_self]
  rw [lintegral_nnreal_eq_lintegral_toNNReal_Ioi, lintegral_nnreal_eq_lintegral_toNNReal_Ioi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hx) ENNReal.coe_ne_top, one_mul]

lemma eLorentzNorm'_exponent_top_right {f : α → ε} {μ : Measure α} :
    eLorentzNorm' f p ∞ μ = ⨆ t : ℝ≥0, t * distribution f t μ ^ p.toReal⁻¹ := by
  rw [eLorentzNorm']
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, ENNReal.toReal_inv, one_mul]
  rw [eLpNorm_exponent_top (by fun_prop), eLpNormEssSup_withDensity (by fun_prop) (by simp)]
  apply eLpNormEssSup_nnreal_eq_iSup_nnreal (f := fun t ↦ t * distribution f t μ ^ p.toReal⁻¹)
  intro a x ha
  --TODO: use fun_prop here after making the last goals a have
  apply ContinuousWithinAt.ennreal_mul continuous_id'.continuousWithinAt
    ((continuousWithinAt_distribution _).ennrpow_const _)
  · rw [or_iff_not_imp_left]
    push Not
    intro h
    exfalso
    rw [h] at ha
    simp at ha
  · right
    simp

lemma eLorentzNorm'_eq_lintegral_distribution {f : α → ε} {μ : Measure α} (q_ne_zero : q ≠ 0)
    (q_ne_top : q ≠ ∞) :
    eLorentzNorm' f p q μ = (p * ∫⁻ t : ℝ≥0,
      t ^ (q.toReal - 1) * distribution f t μ ^ (q.toReal / p.toReal)) ^ q.toReal⁻¹ := by
  have hq : 0 < q.toReal := ENNReal.toReal_pos q_ne_zero q_ne_top
  rw [eLorentzNorm', eLpNorm_eq_lintegral_rpow_enorm_toReal q_ne_zero q_ne_top (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.toReal_inv, one_div]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume 0] with t ht
  have ht' : (t : ℝ≥0∞) ≠ 0 := by simpa using ht
  simp only [Pi.mul_apply, enorm_eq_self, ENNReal.toReal_inv]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, ← mul_assoc,
    ENNReal.rpow_sub _ _ ht' ENNReal.coe_ne_top, ENNReal.rpow_one, ENNReal.div_eq_inv_mul,
    inv_mul_eq_div]

lemma eLorentzNorm'_mono_enorm_ae {f : α → ε'} {g : α → ε} {μ : Measure α}
    (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLorentzNorm' f p q μ ≤ eLorentzNorm' g p q μ := by
  rw [eLorentzNorm', eLorentzNorm']
  gcongr
  apply eLpNorm_mono_enorm (by fun_prop)
  intro x
  simp only [ENNReal.toReal_inv, enorm_eq_self]
  gcongr

/-- The Lorentz seminorm `‖f‖_{L^{p,q}}` of a function. It is equal to `eLorentzNorm' f p q μ` for
`0 < p < ∞`, to `0` for `p = 0` or `q = 0`, and to `eLpNormEssSup f μ` for `p = q = ∞`.
For `p = ∞` and `0 < q < ∞`, it is `∞ * eLpNormEssSup f μ`.
For functions which are not almost everywhere strongly measurable, it is defined to be `∞`. -/
def eLorentzNorm [TopologicalSpace ε] (f : α → ε) (p q : ℝ≥0∞)
    (μ : Measure α := by volume_tac) : ℝ≥0∞ :=
  open scoped Classical in
  if AEStronglyMeasurable f μ then
  if p = 0 then 0 else if p = ∞ then
    (if q = 0 then 0 else if q = ∞ then eLpNormEssSup f μ else ∞ * eLpNormEssSup f μ)
  else eLorentzNorm' f p q μ
  else ∞

variable {μ : Measure α}

theorem eLorentzNorm_of_not_aestronglyMeasurable [TopologicalSpace ε]
    {f : α → ε} {p q : ℝ≥0∞} (h : ¬ AEStronglyMeasurable f μ) :
    eLorentzNorm f p q μ = ∞ := by
  simp [eLorentzNorm, h]

theorem aestronglyMeasurable_of_eLorentzNorm_ne_top [TopologicalSpace ε]
    {f : α → ε} {p q : ℝ≥0∞} (h : eLorentzNorm f p q μ ≠ ∞) : AEStronglyMeasurable f μ := by
  contrapose h
  exact eLorentzNorm_of_not_aestronglyMeasurable h

theorem eLorentzNorm_eq_eLorentzNorm' [TopologicalSpace ε]
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f p q μ = eLorentzNorm' f p q μ := by
  simp [eLorentzNorm, hp_ne_zero, hp_ne_top, hf]

lemma eLorentzNorm_eq_lintegral_distribution [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0)
    (q_ne_top : q ≠ ∞) :
    eLorentzNorm f p q μ = (p * ∫⁻ t : ℝ≥0,
      t ^ (q.toReal - 1) * distribution f t μ ^ (q.toReal / p.toReal)) ^ q.toReal⁻¹ := by
  rw [eLorentzNorm_eq_eLorentzNorm' p_ne_zero p_ne_top hf,
    eLorentzNorm'_eq_lintegral_distribution q_ne_zero q_ne_top]

lemma eLorentzNorm_exponent_one_right [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm f p 1 μ = p * ∫⁻ t : ℝ≥0, distribution f t μ ^ p.toReal⁻¹ := by
  rw [eLorentzNorm_eq_eLorentzNorm' p_ne_zero p_ne_top hf, eLorentzNorm'_exponent_one_right]

lemma eLorentzNorm_exponent_top_right [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) :
    eLorentzNorm f p ∞ μ = ⨆ t : ℝ≥0, t * distribution f t μ ^ p.toReal⁻¹ := by
  rw [eLorentzNorm_eq_eLorentzNorm' p_ne_zero p_ne_top hf, eLorentzNorm'_exponent_top_right]

/-- A Chebyshev-type inequality for the Lorentz seminorm with second exponent `∞`. -/
lemma mul_distribution_rpow_le_eLorentzNorm_exponent_top_right [TopologicalSpace ε]
    {f : α → ε} (hf : AEStronglyMeasurable f μ) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (t : ℝ≥0) :
    t * distribution f t μ ^ p.toReal⁻¹ ≤ eLorentzNorm f p ∞ μ := by
  rw [eLorentzNorm_exponent_top_right hf p_ne_zero p_ne_top]
  exact le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t μ ^ p.toReal⁻¹) t

@[simp]
lemma eLorentzNorm_exponent_zero [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f 0 q μ = 0 := by
  simpa [eLorentzNorm]

@[simp]
lemma eLorentzNorm_exponent_zero_right [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f p 0 μ = 0 := by
  simp [eLorentzNorm, hf]

@[simp]
lemma eLorentzNorm_exponent_top_top [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f ∞ ∞ μ = eLpNormEssSup f μ := by
  simp [eLorentzNorm, hf]

lemma eLorentzNorm_exponent_top_of_eLpNormEssSup_ne_zero [TopologicalSpace ε] {f : α → ε}
    (q_ne_zero : q ≠ 0) (q_ne_top : q ≠ ∞) (hf : eLpNormEssSup f μ ≠ 0) :
    eLorentzNorm f ∞ q μ = ∞ := by
  simp [eLorentzNorm, q_ne_zero, q_ne_top, ENNReal.top_mul hf]

lemma eLorentzNorm_exponent_top_of_not_ae_eq_zero {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
    {f : α → ε} (q_ne_zero : q ≠ 0) (q_ne_top : q ≠ ∞) (hf : ¬ f =ᵐ[μ] 0) :
    eLorentzNorm f ∞ q μ = ∞ := by
  apply eLorentzNorm_exponent_top_of_eLpNormEssSup_ne_zero q_ne_zero q_ne_top
  contrapose hf
  exact eLpNormEssSup_eq_zero_iff.mp hf

lemma eLorentzNorm_mono_enorm_ae [TopologicalSpace ε] [TopologicalSpace ε']
    {f : α → ε} {g : α → ε'} (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ := by
  simp only [eLorentzNorm, hf, ↓reduceIte]
  split_ifs <;> first
    | exact le_rfl | exact le_top | exact essSup_mono_ae h
    | (gcongr; exact essSup_mono_ae h) | exact eLorentzNorm'_mono_enorm_ae h

/-- The property that `f : α → ε` has finite Lorentz seminorm `‖f‖_{L^{p,q}}`.
This implies that `f` is almost everywhere strongly measurable. -/
def MemLorentz [TopologicalSpace ε] (f : α → ε) (p q : ℝ≥0∞) (μ : Measure α := by volume_tac) :
    Prop :=
  eLorentzNorm f p q μ < ∞

lemma memLorentz_iff [TopologicalSpace ε] {f : α → ε} :
    MemLorentz f p q μ ↔ eLorentzNorm f p q μ < ∞ := Iff.rfl

theorem MemLorentz.eLorentzNorm_lt_top [TopologicalSpace ε] {f : α → ε}
    (hf : MemLorentz f p q μ) : eLorentzNorm f p q μ < ∞ :=
  hf

@[aesop (rule_sets := [finiteness]) unsafe 95% apply]
theorem MemLorentz.eLorentzNorm_ne_top [TopologicalSpace ε] {f : α → ε}
    (hf : MemLorentz f p q μ) : eLorentzNorm f p q μ ≠ ∞ :=
  hf.ne

theorem MemLorentz.aestronglyMeasurable [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0∞}
  (h : MemLorentz f p q μ) :
    AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_eLorentzNorm_ne_top h.ne

lemma MemLorentz.aemeasurable [MeasurableSpace ε] [TopologicalSpace ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] [BorelSpace ε]
    {f : α → ε} {p : ℝ≥0∞} (hf : MemLorentz f p q μ) :
    AEMeasurable f μ :=
  hf.aestronglyMeasurable.aemeasurable

end Lorentz

end MeasureTheory
