module

public import Carleson.ToMathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Carleson.ToMathlib.MeasureTheory.Integral.Layercake
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Defs
public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Carleson.ToMathlib.MeasureTheory.Function.LpNorm.Misc
public import Carleson.ToMathlib.Topology.ContinuousOn

/-!
# Basic properties of the Lorentz seminorm

This file contains basic properties of `eLorentzNorm`, analogous to those of `eLpNorm` in
`Mathlib.MeasureTheory.Function.LpSeminorm.Basic`.

## Main results

* `eLorentzNorm_congr_ae`, `eLorentzNorm_congr_enorm_ae`: the Lorentz seminorm only depends on
  the almost everywhere class of `‖f‖ₑ`.
* `eLorentzNorm_eq_zero_iff`: for `p ≠ 0` and `q ≠ 0`, the Lorentz seminorm of `f` vanishes iff
  `f` is almost everywhere zero.
* `eLorentzNorm_congr_distribution`: the Lorentz seminorm only depends on the measurability of a
  function and on its distribution function.
* `eLorentzNorm_eq_eLpNorm`: `eLorentzNorm f p p μ = eLpNorm f p μ`.
* `eLorentzNorm_const`: the Lorentz seminorm of a constant function.
* `eLorentzNorm_enorm_rpow`: `‖ ‖f‖ₑ ^ r ‖_{L^{p,q}} = ‖f‖_{L^{pr,qr}} ^ r`.
* operations on the measure: `eLorentzNorm_mono_measure`, `eLorentzNorm_add_measure_le`,
  `eLorentzNorm_smul_measure_of_ne_zero`, `eLorentzNorm_map_measure`.

Results about indicator functions are in `LorentzSeminorm.Indicator`, results about trimmed measures
in `LorentzSeminorm.Trim`.
-/

-- Upstreaming status: more analogues to mathlib lemmas about eLpNorm could be added

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal Topology

variable {α β ε ε' E F G : Type*} {m m0 : MeasurableSpace α} {mβ : MeasurableSpace β}
  {p q : ℝ≥0∞} {μ ν : Measure α} [ENorm ε]
  [ENorm ε'] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

namespace MeasureTheory

section Zero

variable [TopologicalSpace ε] {f : α → ε}

@[simp]
theorem memLorentz_exponent_zero_iff_aestronglyMeasurable :
    MemLorentz f 0 q μ ↔ AEStronglyMeasurable f μ :=
  ⟨MemLorentz.aestronglyMeasurable, fun hf ↦ by simp [memLorentz_iff, hf]⟩

@[simp]
theorem memLorentz_exponent_zero_right_iff_aestronglyMeasurable :
    MemLorentz f p 0 μ ↔ AEStronglyMeasurable f μ :=
  ⟨MemLorentz.aestronglyMeasurable, fun hf ↦ by simp [memLorentz_iff, hf]⟩

@[simp]
theorem eLorentzNorm_measure_zero : eLorentzNorm f p q (0 : Measure α) = 0 := by
  have hf : AEStronglyMeasurable f (0 : Measure α) := aestronglyMeasurable_zero_measure f
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  by_cases p_top : p = ∞
  · simp [eLorentzNorm, hf, p_top]
  have hp : 0 < p.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos p_zero p_top)
  simp [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf, eLorentzNorm', distribution,
    ENNReal.zero_rpow_of_pos hp]

@[simp]
theorem memLorentz_measure_zero : MemLorentz f p q (0 : Measure α) := by
  simp [memLorentz_iff]

end Zero

section Congruence

theorem eLorentzNorm_congr_enorm_ae [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε'}
    {g : α → ε} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  le_antisymm (eLorentzNorm_mono_enorm_ae hf (EventuallyEq.le hfg))
    (eLorentzNorm_mono_enorm_ae hg (EventuallyEq.symm hfg).le)

theorem eLorentzNorm_congr_ae [TopologicalSpace ε'] {f g : α → ε'} (hfg : f =ᵐ[μ] g) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_congr_enorm_ae hf (hf.congr hfg) <| hfg.mono fun _x hx => hx ▸ rfl
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf,
      eLorentzNorm_of_not_aestronglyMeasurable ((aestronglyMeasurable_congr hfg).not.mp hf)]

/-- The Lorentz seminorm only depends on the measurability of a function and on its distribution
function. -/
theorem eLorentzNorm_congr_distribution [TopologicalSpace ε] [TopologicalSpace ε'] {β : Type*}
    {mβ : MeasurableSpace β} {f : α → ε} {g : β → ε'} {ν : Measure β}
    (hfg : AEStronglyMeasurable f μ ↔ AEStronglyMeasurable g ν)
    (hd : ∀ t, distribution f t μ = distribution g t ν) :
    eLorentzNorm f p q μ = eLorentzNorm g p q ν := by
  have hess : eLpNormEssSup f μ = eLpNormEssSup g ν := by
    simp only [eLpNormEssSup_eq_sInf_distribution, hd]
  by_cases hf : AEStronglyMeasurable f μ
  · simp only [eLorentzNorm, eLorentzNorm', hf, hfg.mp hf, hd, hess, ↓reduceIte]
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf,
      eLorentzNorm_of_not_aestronglyMeasurable (mt hfg.mpr hf)]

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
@[simp]
theorem eLorentzNorm_enorm (f : α → ε) (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_enorm_ae hf.enorm.aestronglyMeasurable hf <|
    Eventually.of_forall fun _ => enorm_enorm _

theorem eLorentzNorm_mono_nnnorm_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_enorm_ae hf <| h.mono fun _ hx ↦ ENNReal.coe_le_coe.mpr hx

theorem eLorentzNorm_mono_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_enorm_ae hf (by simpa only [enorm_le_iff_norm_le] using h)

theorem eLorentzNorm_mono_ae_real {f : α → F} {g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_ae hf <| h.mono fun _x hx ↦
    hx.trans ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)

theorem eLorentzNorm_mono_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_enorm_ae hf (Eventually.of_forall h)

theorem eLorentzNorm_mono_nnnorm {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖₊ ≤ ‖g x‖₊) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_nnnorm_ae hf (Eventually.of_forall h)

theorem eLorentzNorm_mono {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_ae hf (Eventually.of_forall h)

theorem eLorentzNorm_mono_real {f : α → F} {g : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ ≤ g x) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ :=
  eLorentzNorm_mono_ae_real hf (Eventually.of_forall h)

theorem eLorentzNorm_congr_nnnorm_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  le_antisymm (eLorentzNorm_mono_nnnorm_ae hf <| EventuallyEq.le hfg)
    (eLorentzNorm_mono_nnnorm_ae hg (EventuallyEq.symm hfg).le)

theorem eLorentzNorm_congr_norm_ae {f : α → F} {g : α → G} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  eLorentzNorm_congr_nnnorm_ae hf hg <| hfg.mono fun _x hx ↦ NNReal.eq hx

@[simp]
theorem eLorentzNorm_norm (f : α → F) (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (fun x ↦ ‖f x‖) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_norm_ae hf.norm hf <| Eventually.of_forall fun _ ↦ norm_norm _

end Congruence

section MemLorentz

theorem memLorentz_congr_ae [TopologicalSpace ε] {f g : α → ε} (hfg : f =ᵐ[μ] g) :
    MemLorentz f p q μ ↔ MemLorentz g p q μ := by
  rw [memLorentz_iff, memLorentz_iff, eLorentzNorm_congr_ae hfg]

theorem MemLorentz.ae_eq [TopologicalSpace ε] {f g : α → ε} (hfg : f =ᵐ[μ] g)
    (hf : MemLorentz f p q μ) : MemLorentz g p q μ :=
  (memLorentz_congr_ae hfg).1 hf

theorem MemLorentz.of_le_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hg : MemLorentz g p q μ) (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) : MemLorentz f p q μ :=
  (eLorentzNorm_mono_enorm_ae hf hfg).trans_lt hg

theorem MemLorentz.of_le {f : α → E} {g : α → F} (hg : MemLorentz g p q μ)
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : MemLorentz f p q μ :=
  (eLorentzNorm_mono_ae hf hfg).trans_lt hg

alias MemLorentz.mono := MemLorentz.of_le

theorem MemLorentz.mono'_enorm [TopologicalSpace ε] {f : α → ε} {g : α → ℝ≥0∞}
    (hg : MemLorentz g p q μ) (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ a ∂μ, ‖f a‖ₑ ≤ g a) :
    MemLorentz f p q μ :=
  hg.of_le_enorm hf <| h.mono fun _x hx ↦ le_trans hx le_rfl

theorem MemLorentz.mono' {f : α → E} {g : α → ℝ} (hg : MemLorentz g p q μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ g a) : MemLorentz f p q μ :=
  hg.of_le hf <| h.mono fun _x hx ↦ le_trans hx (le_abs_self _)

theorem MemLorentz.congr_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hf : MemLorentz f p q μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ a ∂μ, ‖f a‖ₑ = ‖g a‖ₑ) : MemLorentz g p q μ :=
  hf.of_le_enorm hg <| EventuallyEq.le <| EventuallyEq.symm h

theorem MemLorentz.congr_norm {f : α → E} {g : α → F} (hf : MemLorentz f p q μ)
    (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ a ∂μ, ‖f a‖ = ‖g a‖) : MemLorentz g p q μ :=
  hf.mono hg <| EventuallyEq.le <| EventuallyEq.symm h

theorem memLorentz_congr_enorm [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε}
    {g : α → ε'} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ᵐ a ∂μ, ‖f a‖ₑ = ‖g a‖ₑ) :
    MemLorentz f p q μ ↔ MemLorentz g p q μ :=
  ⟨fun h2f ↦ h2f.congr_enorm hg h, fun h2g ↦ h2g.congr_enorm hf <| EventuallyEq.symm h⟩

theorem memLorentz_congr_norm {f : α → E} {g : α → F} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (h : ∀ᵐ a ∂μ, ‖f a‖ = ‖g a‖) :
    MemLorentz f p q μ ↔ MemLorentz g p q μ :=
  ⟨fun h2f ↦ h2f.congr_norm hg h, fun h2g ↦ h2g.congr_norm hf <| EventuallyEq.symm h⟩

theorem MemLorentz.enorm {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}
    (h : MemLorentz f p q μ) : MemLorentz (‖f ·‖ₑ) p q μ := by
  rw [memLorentz_iff, eLorentzNorm_enorm _ h.aestronglyMeasurable]
  exact h

theorem MemLorentz.norm {f : α → E} (h : MemLorentz f p q μ) :
    MemLorentz (fun x ↦ ‖f x‖) p q μ :=
  h.of_le h.aestronglyMeasurable.norm (Eventually.of_forall fun x ↦ by simp)

theorem memLorentz_enorm_iff {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    MemLorentz (‖f ·‖ₑ) p q μ ↔ MemLorentz f p q μ :=
  ⟨fun h ↦ by rw [memLorentz_iff, ← eLorentzNorm_enorm _ hf]; exact h, fun h ↦ h.enorm⟩

theorem memLorentz_norm_iff {f : α → E} (hf : AEStronglyMeasurable f μ) :
    MemLorentz (fun x ↦ ‖f x‖) p q μ ↔ MemLorentz f p q μ :=
  ⟨fun h ↦ by rw [memLorentz_iff, ← eLorentzNorm_norm _ hf]; exact h, fun h ↦ h.norm⟩

theorem memLorentz_top_top_of_bound_enorm [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (C : ℝ≥0) (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    MemLorentz f ∞ ∞ μ := by
  rw [memLorentz_iff, eLorentzNorm_exponent_top_top hf]
  exact eLpNormEssSup_lt_top_of_ae_enorm_bound hfC

theorem memLorentz_top_top_of_bound {f : α → E} (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLorentz f ∞ ∞ μ := by
  rw [memLorentz_iff, eLorentzNorm_exponent_top_top hf]
  exact eLpNormEssSup_lt_top_of_ae_bound hfC

end MemLorentz

lemma eLorentzNorm'_zero_of_ae_enorm_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eLorentzNorm' f p q μ = 0 := by
  have hp : 0 < p.toReal⁻¹ := inv_pos.mpr (ENNReal.toReal_pos p_ne_zero p_ne_top)
  simp [eLorentzNorm', distribution_zero_of_ae_enorm_zero (f := f) h,
    ENNReal.zero_rpow_of_pos hp]

section ESeminormedAddMonoid

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

lemma eLorentzNorm_zero_of_ae_enorm_zero' {f : α → ε} (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eLorentzNorm f p q μ = 0 := by
  have hess : eLpNormEssSup f μ = 0 := ENNReal.essSup_eq_zero_iff.mpr h
  by_cases p_zero : p = 0
  · simp [eLorentzNorm, hf, p_zero]
  by_cases p_top : p = ∞
  · simp [eLorentzNorm, hf, p_top, hess]
  rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf]
  exact eLorentzNorm'_zero_of_ae_enorm_zero p_zero p_top h

lemma eLorentzNorm'_eq_zero_of_ae_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (h : f =ᵐ[μ] 0) :
    eLorentzNorm' f p q μ = 0 :=
  eLorentzNorm'_zero_of_ae_enorm_zero p_ne_zero p_ne_top <| by
    filter_upwards [h] with x hx using by simp [hx]

lemma eLorentzNorm_eq_zero_of_ae_zero {f : α → ε} (h : f =ᵐ[μ] 0) :
    eLorentzNorm f p q μ = 0 :=
  eLorentzNorm_zero_of_ae_enorm_zero' (aestronglyMeasurable_zero.congr h.symm) <| by
    filter_upwards [h] with x hx using by simp [hx]

@[to_fun (attr := simp) eLorentzNorm_fun_zero]
lemma eLorentzNorm_zero : eLorentzNorm (0 : α → ε) p q μ = 0 :=
  eLorentzNorm_eq_zero_of_ae_zero EventuallyEq.rfl

@[to_fun (attr := simp)]
lemma MemLorentz.zero : MemLorentz (0 : α → ε) p q μ := by
  simp [memLorentz_iff]

@[simp]
lemma eLorentzNorm_of_isEmpty [IsEmpty α] (f : α → ε) (p q : ℝ≥0∞) :
    eLorentzNorm f p q μ = 0 := by
  simp [Subsingleton.elim f 0]

end ESeminormedAddMonoid

section ENormedAddMonoid

variable {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]

lemma eLorentzNorm_zero_of_ae_enorm_zero {f : α → ε} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    eLorentzNorm f p q μ = 0 :=
  eLorentzNorm_eq_zero_of_ae_zero <| by
    filter_upwards [h] with x hx using (ENormedAddMonoid.enorm_eq_zero (f x)).mp hx

theorem ae_eq_zero_of_eLorentzNorm'_eq_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞)
    (q_ne_zero : q ≠ 0) (h : eLorentzNorm' f p q μ = 0) :
    f =ᵐ[μ] 0 := by
  rw [eLorentzNorm', mul_eq_zero, eLpNorm_eq_zero_iff q_ne_zero] at h
  contrapose! h
  constructor
  · simp [p_ne_zero]
  rw [withDensity_ae_eq (by fun_prop) (by simp)]
  simp_rw [← Measure.measure_support_eq_zero_iff]
  simp only [ENNReal.toReal_inv, Function.support_mul, Function.support_ofNNReal]
  rw [Function.support_rpow_of_pos (inv_pos.mpr (ENNReal.toReal_pos p_ne_zero p_ne_top))]
  have : (fun x : ℝ≥0 ↦ distribution f x μ) = (distribution f · μ) ∘ ENNReal.ofNNReal := rfl
  rw [this, Function.support_comp_eq_preimage, support_distribution, ENNReal.ofNNReal_preimage,
      Set.sdiff_singleton_eq_self (by simp), ENNReal.toNNReal_Iio]
  split_ifs with h'
  · simp only [Set.inter_univ, ne_eq]
    rw [NNReal.volume_Ioi]
    simp
  · rw [Set.Ioi_inter_Iio, NNReal.volume_Ioo]
    simp only [ENNReal.coe_zero, tsub_zero, ENNReal.coe_eq_zero, ne_eq]
    rw [ENNReal.toNNReal_eq_zero_iff]
    simp only [eLpNormEssSup_eq_zero_iff, not_or]
    use h

theorem eLorentzNorm'_eq_zero_iff {f : α → ε}
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) :
    eLorentzNorm' f p q μ = 0 ↔ f =ᵐ[μ] 0 :=
  ⟨ae_eq_zero_of_eLorentzNorm'_eq_zero p_ne_zero p_ne_top q_ne_zero,
    eLorentzNorm'_eq_zero_of_ae_zero p_ne_zero p_ne_top⟩

theorem eLorentzNorm_eq_zero_iff {f : α → ε}
    (p_ne_zero : p ≠ 0) (q_ne_zero : q ≠ 0) :
    eLorentzNorm f p q μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun h ↦ ?_, eLorentzNorm_eq_zero_of_ae_zero⟩
  have hf := aestronglyMeasurable_of_eLorentzNorm_ne_top (h ▸ ENNReal.zero_ne_top)
  simp only [eLorentzNorm, hf, p_ne_zero, q_ne_zero, ↓reduceIte] at h
  split_ifs at h with p_top
  · exact eLpNormEssSup_eq_zero_iff.mp h
  · simpa using h
  · exact ae_eq_zero_of_eLorentzNorm'_eq_zero p_ne_zero p_top q_ne_zero h

end ENormedAddMonoid

section Neg

@[simp]
theorem eLorentzNorm_neg (f : α → F) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (-f) p q μ = eLorentzNorm f p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_congr_enorm_ae hf.neg hf (Eventually.of_forall fun _ ↦ by simp)
  have hf' : ¬ AEStronglyMeasurable (-f) μ := fun h ↦ hf (by simpa using h.neg)
  rw [eLorentzNorm_of_not_aestronglyMeasurable hf', eLorentzNorm_of_not_aestronglyMeasurable hf]

lemma eLorentzNorm_sub_comm (f g : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (f - g) p q μ = eLorentzNorm (g - f) p q μ := by
  simp [← eLorentzNorm_neg (f - g)]

theorem MemLorentz.neg {f : α → E} (hf : MemLorentz f p q μ) : MemLorentz (-f) p q μ := by
  simpa [memLorentz_iff, eLorentzNorm_neg]

theorem memLorentz_neg_iff {f : α → E} : MemLorentz (-f) p q μ ↔ MemLorentz f p q μ :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, MemLorentz.neg⟩

end Neg

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
lemma eLorentzNorm_eq_eLpNorm {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f p p μ = eLpNorm f p μ := by
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  by_cases p_eq_top : p = ∞
  · simp [p_eq_top, hf]
  have hp : 0 < p.toReal := ENNReal.toReal_pos p_zero p_eq_top
  simp only [eLorentzNorm, eLorentzNorm', hf, p_zero, ↓reduceIte, p_eq_top]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal p_zero p_eq_top hf,
    lintegral_enorm_rpow_eq_lintegral_distribution hf hp, ENNReal.ofReal_toReal p_eq_top,
    lintegral_ennreal_eq_lintegral_of_nnreal,
    eLpNorm_eq_lintegral_rpow_enorm_toReal p_zero p_eq_top
      (Measurable.aestronglyMeasurable (by fun_prop)),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (by filter_upwards [Measure.ae_ne volume 0] with x hx; simpa [pos_iff_ne_zero] using hx),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.toReal_inv, one_div]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume 0] with t ht
  have ht' : (t : ℝ≥0∞) ≠ 0 := by simpa using ht
  simp only [Pi.mul_apply, enorm_eq_self]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one, ← mul_assoc, mul_comm, ← ENNReal.rpow_neg_one,
    ← ENNReal.rpow_add _ _ ht' ENNReal.coe_ne_top, neg_add_eq_sub]

variable {ε' : Type*} [TopologicalSpace ε'] [ContinuousENorm ε'] in
lemma memLorentz_iff_memLp {f : α → ε'} : MemLorentz f p p μ ↔ MemLp f p μ :=
  ⟨fun h ↦ (eLorentzNorm_eq_eLpNorm h.aestronglyMeasurable).symm.trans_lt h,
    fun h ↦ (eLorentzNorm_eq_eLpNorm h.aestronglyMeasurable).trans_lt h⟩

section StepDistribution

/-- The Lorentz seminorm of a function whose distribution function is the step function
`t ↦ m * 1_{t < A}`, e.g. a constant function or the indicator function of a constant. -/
lemma eLorentzNorm'_of_distribution_eq_indicator {f : α → ε} {A m : ℝ≥0∞}
    (hd : ∀ t, distribution f t μ = (Set.Iio A).indicator (fun _ ↦ m) t)
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) :
    eLorentzNorm' f p q μ = A * (p / q) ^ (1 / q.toReal) * m ^ (1 / p.toReal) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero p_ne_top
  rcases eq_or_ne q ∞ with rfl | q_ne_top
  · have hp' : 0 < p.toReal⁻¹ := inv_pos.mpr hp
    simp only [ENNReal.div_top, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, one_div]
    rw [eLorentzNorm'_exponent_top_right]
    calc ⨆ t : ℝ≥0, (t : ℝ≥0∞) * distribution f t μ ^ p.toReal⁻¹
      _ = ⨆ (t : ℝ≥0) (_ : (t : ℝ≥0∞) < A), t * m ^ p.toReal⁻¹ := by
        refine iSup_congr fun t ↦ ?_
        by_cases ht : (t : ℝ≥0∞) < A <;> simp [hd, ht, hp']
      _ = A * m ^ p.toReal⁻¹ := by
        simp_rw [← ENNReal.iSup_mul]
        congr
        exact le_antisymm (iSup₂_le fun t ht ↦ ht.le)
          (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ le_iSup₂_of_le r hr le_rfl)
  have hq : 0 < q.toReal := ENNReal.toReal_pos q_ne_zero q_ne_top
  set S : Set ℝ≥0 := ENNReal.ofNNReal ⁻¹' Set.Iio A
  have hS : MeasurableSet S := measurable_coe_nnreal_ennreal measurableSet_Iio
  have h_eq : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t μ ^ p⁻¹.toReal)
      = m ^ p.toReal⁻¹ • S.indicator (fun t ↦ (t : ℝ≥0∞)) := by
    ext t
    by_cases ht : (t : ℝ≥0∞) < A
    · simp [hd, ht, S, mul_comm]
    · simp [hd, ht, S, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]
  have h_int : ∫⁻ t : ℝ≥0, S.indicator (fun t ↦ (t : ℝ≥0∞)) t ^ q.toReal
      ∂(volume.withDensity (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹)) = A ^ q.toReal / q := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop)]
    calc _
      _ = ∫⁻ t in S, (t : ℝ≥0∞) ^ (q.toReal - 1) := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr_ae
        filter_upwards [Measure.ae_ne volume 0] with t ht
        by_cases htS : t ∈ S
        · simp only [Pi.mul_apply, Set.indicator_of_mem htS]
          rw [ENNReal.rpow_sub _ _ (by simpa) (by simp), ENNReal.rpow_one, ENNReal.div_eq_inv_mul]
        · simp [Set.indicator_of_notMem htS, ENNReal.zero_rpow_of_pos hq]
      _ = ∫⁻ t in Set.Iio A, t ^ (q.toReal - 1) :=
        (setLIntegral_ennreal_eq_setLintegral_of_nnreal
          (f := fun t ↦ t ^ (q.toReal - 1)) measurableSet_Iio).symm
      _ = _ := by
        rw [setLIntegral_Iio_rpow (by linarith), sub_add_cancel, ENNReal.ofReal_toReal q_ne_top]
  rw [eLorentzNorm', h_eq, eLpNorm_const_smul''' (by fun_prop),
    eLpNorm_eq_lintegral_rpow_enorm_toReal q_ne_zero q_ne_top (by fun_prop)]
  simp only [enorm_eq_self]
  rw [h_int, ENNReal.div_rpow_of_nonneg _ _ (by positivity), one_div,
    ENNReal.rpow_rpow_inv hq.ne', ENNReal.div_rpow_of_nonneg _ _ (by positivity),
    ENNReal.toReal_inv]
  simp only [div_eq_mul_inv, one_mul]
  ring

end StepDistribution

section Const

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

theorem eLorentzNorm_const' (c : ε) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ∞) (q_ne_zero : q ≠ 0) :
    eLorentzNorm (fun _ : α ↦ c) p q μ
      = ‖c‖ₑ * (p / q) ^ (1 / q.toReal) * μ Set.univ ^ (1 / p.toReal) := by
  rw [eLorentzNorm_eq_eLorentzNorm' p_ne_zero p_ne_top aestronglyMeasurable_const]
  exact eLorentzNorm'_of_distribution_eq_indicator (fun _ ↦ distribution_const) p_ne_zero p_ne_top
    q_ne_zero

theorem eLorentzNorm_const (c : ε) (p_ne_zero : p ≠ 0) (q_ne_zero : q ≠ 0) (hμ : μ ≠ 0) :
    eLorentzNorm (fun _ : α ↦ c) p q μ
      = ‖c‖ₑ * (p / q) ^ (1 / q.toReal) * μ Set.univ ^ (1 / p.toReal) := by
  rcases eq_or_ne p ∞ with rfl | p_ne_top
  swap
  · exact eLorentzNorm_const' c p_ne_zero p_ne_top q_ne_zero
  rcases eq_or_ne q ∞ with rfl | q_ne_top
  · simp [aestronglyMeasurable_const, eLpNormEssSup_const c hμ]
  have hq : 0 < 1 / q.toReal := by simp [ENNReal.toReal_pos q_ne_zero q_ne_top]
  simp only [eLorentzNorm, aestronglyMeasurable_const, ↓reduceIte, ENNReal.top_ne_zero, q_ne_zero,
    q_ne_top, eLpNormEssSup_const c hμ, ENNReal.top_div_of_ne_top q_ne_top,
    ENNReal.top_rpow_of_pos hq, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
  rw [mul_comm]

theorem memLorentz_const_enorm {c : ε} (hc : ‖c‖ₑ ≠ ∞) [IsFiniteMeasure μ] (p_ne_top : p ≠ ∞) :
    MemLorentz (fun _ : α ↦ c) p q μ := by
  rcases eq_or_ne p 0 with rfl | p_ne_zero
  · simp [aestronglyMeasurable_const]
  rcases eq_or_ne q 0 with rfl | q_ne_zero
  · simp [aestronglyMeasurable_const]
  rw [memLorentz_iff, eLorentzNorm_const' c p_ne_zero p_ne_top q_ne_zero]
  have : p / q ≠ ∞ := ENNReal.div_ne_top p_ne_top q_ne_zero
  have : 0 ≤ 1 / q.toReal := by positivity
  have : 0 ≤ 1 / p.toReal := by positivity
  finiteness

theorem memLorentz_const (c : E) [IsFiniteMeasure μ] (p_ne_top : p ≠ ∞) :
    MemLorentz (fun _ : α ↦ c) p q μ :=
  memLorentz_const_enorm enorm_ne_top p_ne_top

theorem memLorentz_top_top_const_enorm {c : ε} (hc : ‖c‖ₑ ≠ ∞) :
    MemLorentz (fun _ : α ↦ c) ∞ ∞ μ :=
  memLorentz_top_top_of_bound_enorm aestronglyMeasurable_const ‖c‖ₑ.toNNReal
    (Eventually.of_forall fun _ ↦ by simp [ENNReal.coe_toNNReal hc])

theorem memLorentz_top_top_const (c : E) : MemLorentz (fun _ : α ↦ c) ∞ ∞ μ :=
  memLorentz_top_top_const_enorm enorm_ne_top

theorem eLorentzNorm_le_of_ae_enorm_bound {f : α → ε} {C : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLorentzNorm f p q μ ≤ C * (p / q) ^ (1 / q.toReal) * μ Set.univ ^ (1 / p.toReal) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  rcases eq_or_ne p 0 with rfl | p_ne_zero
  · simp [hf]
  rcases eq_or_ne q 0 with rfl | q_ne_zero
  · simp [hf]
  refine (eLorentzNorm_mono_enorm_ae (g := fun _ : α ↦ C) hf (by simpa using hfC)).trans_eq ?_
  rw [eLorentzNorm_const C p_ne_zero q_ne_zero (NeZero.ne μ), enorm_eq_self]

theorem MemLorentz.of_enorm_bound [IsFiniteMeasure μ] {f : α → ε} (hf : AEStronglyMeasurable f μ)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) (p_ne_top : p ≠ ∞) :
    MemLorentz f p q μ :=
  (memLorentz_const_enorm (c := C) (by simpa) p_ne_top).of_le_enorm hf (by simpa using hfC)

theorem MemLorentz.of_bound [IsFiniteMeasure μ] {f : α → E} (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (p_ne_top : p ≠ ∞) : MemLorentz f p q μ :=
  (memLorentz_const C p_ne_top).of_le hf (hfC.mono fun _x hx ↦ le_trans hx (le_abs_self _))

end Const

section EnormRpow

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

theorem eLorentzNorm_enorm_rpow (f : α → ε) (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 < r) :
    eLorentzNorm (‖f ·‖ₑ ^ r) p q μ
      = eLorentzNorm f (p * ENNReal.ofReal r) (q * ENNReal.ofReal r) μ ^ r := by
  have hg : AEStronglyMeasurable (‖f ·‖ₑ ^ r) μ := by fun_prop
  have hR0 : ENNReal.ofReal r ≠ 0 := by simpa using hr
  have hRtop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hd (t : ℝ≥0∞) : distribution (‖f ·‖ₑ ^ r) t μ = distribution f (t ^ r⁻¹) μ :=
    distribution_enorm_rpow f hr
  by_cases p_zero : p = 0
  · simp [p_zero, hf, hg, ENNReal.zero_rpow_of_pos hr]
  by_cases q_zero : q = 0
  · simp [q_zero, hf, hg, ENNReal.zero_rpow_of_pos hr]
  have hqR0 : q * ENNReal.ofReal r ≠ 0 := mul_ne_zero q_zero hR0
  by_cases p_top : p = ∞
  · have hess : eLpNormEssSup (‖f ·‖ₑ ^ r) μ = eLpNormEssSup f μ ^ r := by
      simp only [eLpNormEssSup_eq_essSup_enorm, enorm_eq_self]
      have h_rpow_mono := ENNReal.strictMono_rpow_of_pos hr
      have h_rpow_surj := (ENNReal.rpow_left_bijective hr.ne.symm).2
      let iso := h_rpow_mono.orderIsoOfSurjective _ h_rpow_surj
      exact (iso.essSup_apply (fun x ↦ ‖f x‖ₑ) μ).symm
    have hpR : p * ENNReal.ofReal r = ∞ := by rw [p_top, ENNReal.top_mul hR0]
    rw [hpR]
    by_cases q_top : q = ∞
    · rw [p_top, q_top, ENNReal.top_mul hR0, eLorentzNorm_exponent_top_top hg,
        eLorentzNorm_exponent_top_top hf, hess]
    have hqRtop : q * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top q_top hRtop
    simp only [eLorentzNorm, hf, hg, p_top, q_zero, q_top, hqR0, hqRtop, hess, ↓reduceIte,
      ENNReal.top_ne_zero]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.top_rpow_of_pos hr]
  have hpR0 : p * ENNReal.ofReal r ≠ 0 := mul_ne_zero p_zero hR0
  have hpRtop : p * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top p_top hRtop
  have hpR : (p * ENNReal.ofReal r).toReal = p.toReal * r := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos p_zero p_top
  have hcoe (s : ℝ≥0) : ((s : ℝ≥0∞) ^ r) ^ r⁻¹ = s := ENNReal.rpow_rpow_inv hr.ne' _
  by_cases q_top : q = ∞
  · rw [q_top, ENNReal.top_mul hR0, eLorentzNorm_exponent_top_right hg p_zero p_top,
      eLorentzNorm_exponent_top_right hf hpR0 hpRtop, hpR]
    simp only [hd]
    -- the identity `s * d_f(s) ^ (1 / (p r)) = (s ^ r * d_f(s) ^ (1 / p)) ^ (1 / r)`
    have key (s : ℝ≥0∞) : s * distribution f s μ ^ (p.toReal * r)⁻¹
        = (s ^ r * distribution f s μ ^ p.toReal⁻¹) ^ r⁻¹ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv hr.ne',
        ← ENNReal.rpow_mul, mul_inv]
    apply le_antisymm
    · refine iSup_le fun t ↦ ?_
      have ht : ((t : ℝ≥0∞) ^ r⁻¹) = ((t ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) :=
        (ENNReal.coe_rpow_of_nonneg _ (by positivity)).symm
      calc (t : ℝ≥0∞) * distribution f ((t : ℝ≥0∞) ^ r⁻¹) μ ^ p.toReal⁻¹
        _ = (((t ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) * distribution f ((t ^ r⁻¹ : ℝ≥0) : ℝ≥0∞) μ
              ^ (p.toReal * r)⁻¹) ^ r := by
          rw [key, ← ht, ENNReal.rpow_inv_rpow hr.ne', ENNReal.rpow_inv_rpow hr.ne']
        _ ≤ _ := ENNReal.rpow_le_rpow (le_iSup (fun s : ℝ≥0 ↦
              (s : ℝ≥0∞) * distribution f s μ ^ (p.toReal * r)⁻¹) _) hr.le
    · rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hr), ENNReal.rpow_rpow_inv hr.ne']
      refine iSup_le fun s ↦ ?_
      rw [key]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      have hs : ((s : ℝ≥0∞) ^ r) = ((s ^ r : ℝ≥0) : ℝ≥0∞) :=
        (ENNReal.coe_rpow_of_nonneg _ hr.le).symm
      calc (s : ℝ≥0∞) ^ r * distribution f s μ ^ p.toReal⁻¹
        _ = ((s ^ r : ℝ≥0) : ℝ≥0∞) * distribution f (((s ^ r : ℝ≥0) : ℝ≥0∞) ^ r⁻¹) μ
              ^ p.toReal⁻¹ := by rw [← hs, hcoe]
        _ ≤ _ := le_iSup (fun t : ℝ≥0 ↦
              (t : ℝ≥0∞) * distribution f ((t : ℝ≥0∞) ^ r⁻¹) μ ^ p.toReal⁻¹) _
  have hqRtop : q * ENNReal.ofReal r ≠ ∞ := ENNReal.mul_ne_top q_top hRtop
  have hqR : (q * ENNReal.ofReal r).toReal = q.toReal * r := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos q_zero q_top
  rw [eLorentzNorm_eq_lintegral_distribution hg p_zero p_top q_zero q_top,
    eLorentzNorm_eq_lintegral_distribution hf hpR0 hpRtop hqR0 hqRtop, hpR, hqR,
    ← ENNReal.rpow_mul]
  have hexp : (q.toReal * r)⁻¹ * r = q.toReal⁻¹ := by field_simp
  rw [hexp]
  congr 1
  simp only [hd]
  rw [lintegral_nnreal_comp_rpow hr (fun e ↦ e ^ (q.toReal - 1) *
      distribution f (e ^ r⁻¹) μ ^ (q.toReal / p.toReal)), mul_assoc p,
    ← lintegral_const_mul' _ _ hRtop]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne volume 0] with s hs
  have hs' : (s : ℝ≥0∞) ≠ 0 := by simpa using hs
  rw [hcoe, ← ENNReal.rpow_mul, ← mul_assoc, mul_assoc (ENNReal.ofReal r),
    ← ENNReal.rpow_add _ _ hs' ENNReal.coe_ne_top, mul_div_mul_right _ _ hr.ne', mul_assoc,
    show r - 1 + r * (q.toReal - 1) = q.toReal * r - 1 by ring]

end EnormRpow

section MonoMeasure

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

omit [TopologicalSpace ε] in
lemma eLorentzNorm'_mono_measure (f : α → ε) (hμν : ν ≤ μ) :
    eLorentzNorm' f p q ν ≤ eLorentzNorm' f p q μ := by
  rw [eLorentzNorm', eLorentzNorm']
  gcongr
  refine eLpNorm_mono_enorm (by fun_prop) fun t ↦ ?_
  simp only [enorm_eq_self]
  gcongr
  exact distribution_mono_measure hμν

@[gcongr, mono]
theorem eLorentzNorm_mono_measure (f : α → ε) (hμν : ν ≤ μ) :
    eLorentzNorm f p q ν ≤ eLorentzNorm f p q μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  have hfν : AEStronglyMeasurable f ν := hf.mono_measure hμν
  have hess := eLpNormEssSup_mono_measure f (Measure.absolutelyContinuous_of_le hμν)
  simp only [eLorentzNorm, hf, hfν, ↓reduceIte]
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact hess
  · gcongr
  · exact eLorentzNorm'_mono_measure f hμν

theorem MemLorentz.mono_measure {f : α → ε} (hμν : ν ≤ μ) (hf : MemLorentz f p q μ) :
    MemLorentz f p q ν :=
  (eLorentzNorm_mono_measure f hμν).trans_lt hf

theorem MemLorentz.restrict (s : Set α) {f : α → ε} (hf : MemLorentz f p q μ) :
    MemLorentz f p q (μ.restrict s) :=
  hf.mono_measure Measure.restrict_le_self

/-- Restricting the measure to a set outside of which `‖f‖ₑ` vanishes does not change the Lorentz
seminorm. -/
theorem eLorentzNorm_restrict_eq_of_enorm_support_subset {s : Set α} {f : α → ε}
    (hf : AEStronglyMeasurable f μ) (hsf : ∀ x, ‖f x‖ₑ ≠ 0 → x ∈ s) :
    eLorentzNorm f p q (μ.restrict s) = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_distribution ⟨fun _ ↦ hf, fun _ ↦ hf.restrict⟩ fun t ↦
    Measure.restrict_eq_self _ fun x (hx : t < ‖f x‖ₑ) ↦ hsf x (pos_of_gt hx).ne'

theorem eLorentzNorm_restrict_eq_of_support_subset {ε : Type*} [TopologicalSpace ε]
    [ENormedAddMonoid ε] {s : Set α} {f : α → ε} (hf : AEStronglyMeasurable f μ)
    (hsf : f.support ⊆ s) :
    eLorentzNorm f p q (μ.restrict s) = eLorentzNorm f p q μ :=
  eLorentzNorm_restrict_eq_of_enorm_support_subset hf fun _ hx ↦ hsf (enorm_ne_zero.mp hx)

theorem eLorentzNorm_le_add_measure_right (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm f p q μ ≤ eLorentzNorm f p q (μ + ν) :=
  eLorentzNorm_mono_measure f <| Measure.le_add_right <| le_refl _

theorem eLorentzNorm_le_add_measure_left (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm f p q ν ≤ eLorentzNorm f p q (μ + ν) :=
  eLorentzNorm_mono_measure f <| Measure.le_add_left <| le_refl _

theorem MemLorentz.left_of_add_measure {f : α → ε} (h : MemLorentz f p q (μ + ν)) :
    MemLorentz f p q μ :=
  h.mono_measure <| Measure.le_add_right <| le_refl _

theorem MemLorentz.right_of_add_measure {f : α → ε} (h : MemLorentz f p q (μ + ν)) :
    MemLorentz f p q ν :=
  h.mono_measure <| Measure.le_add_left <| le_refl _

end MonoMeasure

section AddMeasure

open ENNReal

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]

omit [TopologicalSpace ε] [ContinuousENorm ε] in
lemma eLorentzNorm'_add_measure_le [ENorm ε] (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm' f p q (μ + ν)
      ≤ LpAddConst p * LpAddConst q * (eLorentzNorm' f p q μ + eLorentzNorm' f p q ν) := by
  simp only [eLorentzNorm']
  rw [← mul_add, ← mul_assoc, mul_comm (LpAddConst _ * _), mul_assoc]
  gcongr
  rw [mul_comm (LpAddConst _), mul_assoc, mul_add,
    ← eLpNorm_const_smul'' (LpAddConst_lt_top _).ne,
    ← eLpNorm_const_smul'' (LpAddConst_lt_top _).ne]
  refine (eLpNorm_add_le' _).trans' (eLpNorm_mono_enorm (by fun_prop) fun t ↦ ?_)
  simp only [ENNReal.toReal_inv, enorm_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    distribution_add_measure]
  rw [← mul_add, ← mul_add, ← mul_assoc, mul_comm (LpAddConst _), mul_assoc]
  gcongr
  exact ENNReal.rpow_add_le_mul_rpow_add_rpow'' _ _

/-- A quasi-triangle inequality for the Lorentz seminorm with respect to the measure.

The constant `LpAddConst p * LpAddConst q` is optimal unless `p < 1` and `q < 1`:
* taking `ν = μ` shows that the constant has to be at least `LpAddConst p`, since
  `eLorentzNorm f p q (2 • μ) = 2 ^ (1 / p) * eLorentzNorm f p q μ`;
* taking `f` equal to `a` on a set of `μ`-measure `m₁` and to `b` on a disjoint set of `ν`-measure
  `m₂` with `a * m₁ ^ (1 / p) = b * m₂ ^ (1 / p)` and `m₂ / m₁ → 0` shows that the constant has to
  be at least `LpAddConst q`.

If both `p < 1` and `q < 1`, the constant is not optimal: e.g. for `p = q < 1`, the sharp constant
is `LpAddConst p`, since `eLorentzNorm f p p = eLpNorm f p`. -/
-- TODO: find and prove the optimal constant in the case `p < 1` and `q < 1`. It is at least
-- `max (LpAddConst p) (LpAddConst q)` and at most `LpAddConst p * LpAddConst q`.
theorem eLorentzNorm_add_measure_le [PseudoMetrizableSpace ε] (f : α → ε) (μ ν : Measure α) :
    eLorentzNorm f p q (μ + ν)
      ≤ LpAddConst p * LpAddConst q * (eLorentzNorm f p q μ + eLorentzNorm f p q ν) := by
  have hC : LpAddConst p * LpAddConst q ≠ 0 :=
    mul_ne_zero (zero_lt_one.trans_le one_le_LpAddConst).ne'
      (zero_lt_one.trans_le one_le_LpAddConst).ne'
  by_cases hμ : AEStronglyMeasurable f μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hμ, ENNReal.mul_top hC]
  by_cases hν : AEStronglyMeasurable f ν; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hν, ENNReal.mul_top hC]
  have hess : eLpNormEssSup f (μ + ν)
      ≤ LpAddConst p * LpAddConst q * (eLpNormEssSup f μ + eLpNormEssSup f ν) := by
    rw [eLpNormEssSup_add_measure]
    refine (max_le_add_of_nonneg (by simp) (by simp)).trans ?_
    nth_rw 1 [← one_mul (_ + _)]
    gcongr
    rw [← one_mul 1]
    gcongr <;> exact one_le_LpAddConst
  simp only [eLorentzNorm, hμ, hν, hμ.add_measure hν, ↓reduceIte]
  split_ifs
  · simp
  · simp
  · exact hess
  · rw [← mul_add, ← mul_assoc, mul_comm _ ∞, mul_assoc]
    gcongr
  · exact eLorentzNorm'_add_measure_le f μ ν

theorem MemLorentz.add_measure [PseudoMetrizableSpace ε] {f : α → ε} (hμ : MemLorentz f p q μ)
    (hν : MemLorentz f p q ν) :
    MemLorentz f p q (μ + ν) :=
  (eLorentzNorm_add_measure_le f μ ν).trans_lt <| ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (LpAddConst_lt_top _) (LpAddConst_lt_top _))
    (ENNReal.add_lt_top.2 ⟨hμ, hν⟩)

theorem memLorentz_add_measure [PseudoMetrizableSpace ε] {f : α → ε} :
    MemLorentz f p q (μ + ν) ↔ MemLorentz f p q μ ∧ MemLorentz f p q ν where
  mp h := ⟨h.left_of_add_measure, h.right_of_add_measure⟩
  mpr h := h.1.add_measure h.2

end AddMeasure

section SMulMeasure

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε]

omit [TopologicalSpace ε] in
lemma eLorentzNorm'_smul_measure (f : α → ε) (c : ℝ≥0∞) :
    eLorentzNorm' f p q (c • μ) = c ^ p.toReal⁻¹ * eLorentzNorm' f p q μ := by
  have hfun : (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t (c • μ) ^ p.toReal⁻¹)
      = c ^ p.toReal⁻¹ • fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * distribution f t μ ^ p.toReal⁻¹ := by
    ext t
    simp only [distribution_smul_measure, Pi.smul_apply, smul_eq_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    ring
  simp only [eLorentzNorm', ENNReal.toReal_inv]
  rw [hfun, eLpNorm_const_smul''' (by fun_prop)]
  ring

theorem eLorentzNorm_smul_measure_of_ne_zero {c : ℝ≥0∞} (hc : c ≠ 0) (f : α → ε) (p q : ℝ≥0∞)
    (μ : Measure α) :
    eLorentzNorm f p q (c • μ) = c ^ (1 / p).toReal • eLorentzNorm f p q μ := by
  rw [smul_eq_mul, one_div, ENNReal.toReal_inv]
  have hc' : c ^ p.toReal⁻¹ ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hc, (inv_nonneg.mpr ENNReal.toReal_nonneg).not_gt]
  by_cases hf : AEStronglyMeasurable f μ; swap
  · have : ¬ AEStronglyMeasurable f (c • μ) := fun h ↦
      hf (h.mono_ac (Measure.absolutelyContinuous_smul hc))
    rw [eLorentzNorm_of_not_aestronglyMeasurable hf, eLorentzNorm_of_not_aestronglyMeasurable this,
      ENNReal.mul_top hc']
  have hfc : AEStronglyMeasurable f (c • μ) := hf.smul_measure c
  by_cases p_zero : p = 0
  · simp [p_zero, hf, hfc]
  by_cases p_top : p = ∞
  · simp [eLorentzNorm, hf, hfc, p_top, eLpNormEssSup_ennreal_smul_measure hc]
  rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf, eLorentzNorm_eq_eLorentzNorm' p_zero p_top hfc,
    eLorentzNorm'_smul_measure]

theorem MemLorentz.smul_measure {f : α → ε} {c : ℝ≥0∞} (hf : MemLorentz f p q μ) (hc : c ≠ ∞) :
    MemLorentz f p q (c • μ) := by
  obtain rfl | hc0 := eq_or_ne c 0
  · simp
  rw [memLorentz_iff, eLorentzNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hc) hf

end SMulMeasure

section MapMeasure

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {f : α → β} {g : β → ε}

theorem eLorentzNorm_map_measure (hg : AEStronglyMeasurable g (Measure.map f μ))
    (hf : AEMeasurable f μ) :
    eLorentzNorm g p q (Measure.map f μ) = eLorentzNorm (g ∘ f) p q μ :=
  eLorentzNorm_congr_distribution ⟨fun _ ↦ hg.comp_aemeasurable hf, fun _ ↦ hg⟩
    fun _ ↦ distribution_map hg hf

theorem memLorentz_map_measure_iff (hg : AEStronglyMeasurable g (Measure.map f μ))
    (hf : AEMeasurable f μ) :
    MemLorentz g p q (Measure.map f μ) ↔ MemLorentz (g ∘ f) p q μ := by
  rw [memLorentz_iff, memLorentz_iff, eLorentzNorm_map_measure hg hf]

theorem MemLorentz.comp_of_map (hg : MemLorentz g p q (Measure.map f μ)) (hf : AEMeasurable f μ) :
    MemLorentz (g ∘ f) p q μ :=
  (memLorentz_map_measure_iff hg.aestronglyMeasurable hf).1 hg

theorem eLorentzNorm_comp_measurePreserving {ν : Measure β} (hg : AEStronglyMeasurable g ν)
    (hf : MeasurePreserving f μ ν) :
    eLorentzNorm (g ∘ f) p q μ = eLorentzNorm g p q ν :=
  Eq.symm <| hf.map_eq ▸ eLorentzNorm_map_measure (hf.map_eq ▸ hg) hf.aemeasurable

theorem MemLorentz.comp_measurePreserving {ν : Measure β} (hg : MemLorentz g p q ν)
    (hf : MeasurePreserving f μ ν) :
    MemLorentz (g ∘ f) p q μ :=
  .comp_of_map (hf.map_eq.symm ▸ hg) hf.aemeasurable

end MapMeasure

section MeasurableEmbedding

variable {ε : Type*} [TopologicalSpace ε] [ENorm ε] {f : α → β} {g : β → ε}

theorem _root_.MeasurableEmbedding.eLorentzNorm_map_measure (hf : MeasurableEmbedding f) :
    eLorentzNorm g p q (Measure.map f μ) = eLorentzNorm (g ∘ f) p q μ :=
  eLorentzNorm_congr_distribution hf.aestronglyMeasurable_map_iff fun _ ↦ hf.distribution_map

theorem _root_.MeasurableEmbedding.memLorentz_map_measure_iff (hf : MeasurableEmbedding f) :
    MemLorentz g p q (Measure.map f μ) ↔ MemLorentz (g ∘ f) p q μ := by
  rw [memLorentz_iff, memLorentz_iff, hf.eLorentzNorm_map_measure]

theorem _root_.MeasurableEquiv.memLorentz_map_measure_iff (f : α ≃ᵐ β) :
    MemLorentz g p q (Measure.map f μ) ↔ MemLorentz (g ∘ f) p q μ :=
  f.measurableEmbedding.memLorentz_map_measure_iff

end MeasurableEmbedding

end MeasureTheory
