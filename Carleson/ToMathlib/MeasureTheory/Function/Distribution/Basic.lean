module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Carleson.ToMathlib.MeasureTheory.Function.EssSup
public import Carleson.ToMathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Basic properties of the distribution function

## Main results

* Monotonicity and congruence in the function: `distribution_mono_enorm_ae`,
  `distribution_congr_ae`, `distribution_congr_enorm_ae`.
* Relation with the essential supremum: `distribution_eq_zero_iff`,
  `eLpNormEssSup_eq_sInf_distribution`.
* Sums and products: `distribution_le_add_of_ae`, `distribution_add_le`,
  `distribution_add_of_disjoint_support`; scalars: `distribution_const_smul`; monotone limits:
  `distribution_iSup`.
* Indicators and constants: `distribution_indicator_eq`, `distribution_indicator_const`,
  `distribution_const`.
* Operations on the measure: `distribution_smul_measure`, `distribution_add_measure`,
  `distribution_restrict`, `distribution_map`, `distribution_trim`, `distribution_comp_fst`.
-/

@[expose] public section

noncomputable section

open ENNReal Set Function

namespace MeasureTheory

variable {α β ε ε' ε₁ ε₂ : Type*} {m : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ ν : Measure α} {t s : ℝ≥0∞}

section ENorm

variable [ENorm ε] [ENorm ε'] [ENorm ε₁] [ENorm ε₂] {f g : α → ε} {g₁ : α → ε₁} {g₂ : α → ε₂}

/-! ### Zero measure and constant functions -/

@[simp]
lemma distribution_measure_zero : distribution f t (0 : Measure α) = 0 := by
  simp [distribution]

/-! ### Monotonicity and congruence -/

@[gcongr only]
lemma distribution_mono_enorm_ae {g : α → ε'} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    distribution f t μ ≤ distribution g t μ := by
  apply measure_mono_ae
  filter_upwards [h] with x hx hfx
  order

lemma distribution_mono_enorm {g : α → ε'} (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    distribution f t μ ≤ distribution g t μ :=
  distribution_mono_enorm_ae (ae_of_all _ h)

@[gcongr only]
lemma distribution_mono {g : α → ε'} (h₁ : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (h₂ : t ≤ s) :
    distribution f s μ ≤ distribution g t μ :=
  (distribution_mono_enorm_ae h₁).trans (distribution_mono_right h₂)

lemma distribution_congr_ae (h : f =ᵐ[μ] g) :
    distribution f t μ = distribution g t μ := by
  apply measure_congr
  filter_upwards [h] with y hy
  rw [hy]

lemma distribution_congr_enorm_ae {g : α → ε'} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    distribution f t μ = distribution g t μ :=
  le_antisymm (distribution_mono_enorm_ae (h.mono fun _ hx ↦ hx.le))
    (distribution_mono_enorm_ae (h.mono fun _ hx ↦ hx.ge))

@[simp]
lemma distribution_enorm (f : α → ε) : distribution (‖f ·‖ₑ) t μ = distribution f t μ := by
  simp [distribution]

/-! ### Relation with the essential supremum -/

lemma distribution_eq_zero_iff : distribution f t μ = 0 ↔ eLpNormEssSup f μ ≤ t := by
  rw [eLpNormEssSup, essSup_le_iff, ae_iff, distribution]
  simp

lemma distribution_eLpNormEssSup : distribution f (eLpNormEssSup f μ) μ = 0 :=
  meas_essSup_lt

lemma eLpNormEssSup_eq_sInf_distribution (f : α → ε) (μ : Measure α) :
    eLpNormEssSup f μ = sInf {t | distribution f t μ = 0} :=
  essSup_eq_sInf μ _

-- TODO: make this an iff?
lemma distribution_zero_of_ae_enorm_zero (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    distribution f t μ = 0 :=
  measure_mono_null (fun x (hx : t < ‖f x‖ₑ) ↦ (pos_of_gt hx).ne') (ae_iff.mp h)

lemma support_distribution :
    (fun t ↦ distribution f t μ).support = Iio (eLpNormEssSup f μ) := by
  ext t
  simp [distribution_eq_zero_iff]

/-! ### Sums, scalars and powers -/

/-- If (almost) every point where `‖f‖ₑ` exceeds `t` is a point where `‖g₁‖ₑ` exceeds `t₁` or
`‖g₂‖ₑ` exceeds `t₂`, then the distribution function of `f` at `t` is bounded by the sum of those of
`g₁` at `t₁` and `g₂` at `t₂`. -/
lemma distribution_le_add_of_ae {t₁ t₂ : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, t < ‖f x‖ₑ → t₁ < ‖g₁ x‖ₑ ∨ t₂ < ‖g₂ x‖ₑ) :
    distribution f t μ ≤ distribution g₁ t₁ μ + distribution g₂ t₂ μ := by
  refine (measure_mono_ae' (measure_mono_null ?_ (ae_iff.mp h))).trans
    (measure_union_le {x | t₁ < ‖g₁ x‖ₑ} {x | t₂ < ‖g₂ x‖ₑ})
  exact fun _ hx h' ↦ hx.2 (h' hx.1)

lemma distribution_add_le_of_enorm {A : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ A * (‖g₁ x‖ₑ + ‖g₂ x‖ₑ)) :
    distribution f (A * (t + s)) μ ≤ distribution g₁ t μ + distribution g₂ s μ := by
  refine distribution_le_add_of_ae (h.mono fun x hx hfx ↦ ?_)
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  exact hfx.not_ge (hx.trans (by gcongr))

lemma distribution_mul_le_of_enorm {A : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ A * ‖g₁ x‖ₑ * ‖g₂ x‖ₑ) :
    distribution f (A * t * s) μ ≤ distribution g₁ t μ + distribution g₂ s μ := by
  refine distribution_le_add_of_ae (h.mono fun x hx hfx ↦ ?_)
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  exact hfx.not_ge (hx.trans (by gcongr))

/-- If `‖g‖ₑ = c * ‖f‖ₑ`, then the distribution function of `g` at `t` is that of `f` at `t / c`. -/
lemma distribution_eq_of_enorm_eq_mul {g : α → ε'} {c : ℝ≥0∞} (h : c ≠ 0 ∨ t ≠ 0)
    (h' : c ≠ ∞ ∨ t ≠ ∞) (hfg : ∀ x, ‖g x‖ₑ = c * ‖f x‖ₑ) :
    distribution g t μ = distribution f (t / c) μ := by
  simp only [distribution, hfg]
  congr with x
  rw [mul_comm]
  exact (ENNReal.div_lt_iff h h').symm

lemma distribution_enorm_rpow (f : α → ε) {r : ℝ} (hr : 0 < r) :
    distribution (‖f ·‖ₑ ^ r) t μ = distribution f (t ^ r⁻¹) μ := by
  simp only [distribution, enorm_eq_self]
  congr with x
  exact (ENNReal.rpow_inv_lt_iff hr).symm

-- TODO: investigate generalising this to enorm classes
-- This requires adding enorm versions of NormOneClass and NormMulClass
lemma distribution_pow {R : Type*} [SeminormedRing R] [NormOneClass R] [NormMulClass R]
    (f : α → R) (t : ℝ≥0∞) (μ : Measure α) {n : ℕ} (hn : n ≠ 0) :
    distribution (f ^ n) (t ^ n) μ = distribution f t μ := by
  simp_rw [distribution, Pi.pow_apply]
  refine congrArg μ <| ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_ofPred_eq, enorm_pow (f x) n] at hx; simpa using lt_of_pow_lt_pow_left' n hx
  · rw [mem_ofPred_eq, enorm_pow (f x) n]; exact ENNReal.pow_right_strictMono hn hx

/-! ### Operations on the measure -/

lemma distribution_mono_measure (h : ν ≤ μ) : distribution f t ν ≤ distribution f t μ :=
  h _

@[simp]
lemma distribution_smul_measure (c : ℝ≥0∞) :
    distribution f t (c • μ) = c * distribution f t μ := by
  simp [distribution]

@[simp]
lemma distribution_add_measure :
    distribution f t (μ + ν) = distribution f t μ + distribution f t ν := by
  simp [distribution]

lemma distribution_restrict {s : Set α} (hs : NullMeasurableSet s μ) :
    distribution f t (μ.restrict s) = μ ({x | t < ‖f x‖ₑ} ∩ s) :=
  Measure.restrict_apply₀' hs

lemma _root_.MeasurableEmbedding.distribution_map {g : β → ε} {f : α → β}
    (hf : MeasurableEmbedding f) :
    distribution g t (Measure.map f μ) = distribution (g ∘ f) t μ :=
  hf.map_apply _ _

lemma distribution_comp_fst {ν : Measure β} [SFinite ν] :
    distribution (fun x : α × β ↦ f x.1) t (μ.prod ν) = distribution f t μ * ν univ := by
  have : {x : α × β | t < ‖f x.1‖ₑ} = {x | t < ‖f x‖ₑ} ×ˢ Set.univ := by
    ext ⟨x, y⟩
    rw [Set.mem_prod]
    simp
  rw [distribution, distribution, this, Measure.prod_prod]

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

lemma distribution_map {g : β → ε} {f : α → β} (hg : AEStronglyMeasurable g (Measure.map f μ))
    (hf : AEMeasurable f μ) :
    distribution g t (Measure.map f μ) = distribution (g ∘ f) t μ :=
  Measure.map_apply₀ hf (hg.enorm.nullMeasurable measurableSet_Ioi)

lemma distribution_trim {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂) {ν : Measure[m₂] α}
    (hf : StronglyMeasurable[m₁] f) :
    distribution f t (ν.trim hm) = distribution f t ν :=
  trim_measurableSet_eq hm ((@StronglyMeasurable.enorm _ m₁ _ _ _ _ hf) measurableSet_Ioi)

end ContinuousENorm

section ESeminormedAddMonoid

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε}

lemma distribution_add_le :
    distribution (f + g) (t + s) μ ≤ distribution f t μ + distribution g s μ := by
  refine distribution_le_add_of_ae (ae_of_all _ fun x hx ↦ ?_)
  by_contra! h'
  obtain ⟨h₁, h₂⟩ := h'
  exact hx.not_ge ((enorm_add_le _ _).trans (add_le_add h₁ h₂))

lemma distribution_eq_zero_of_ae_zero (h : f =ᵐ[μ] 0) : distribution f t μ = 0 := by
  apply distribution_zero_of_ae_enorm_zero
  filter_upwards [h] with x hx using (by simp [hx])

@[simp] lemma distribution_zero : distribution (0 : α → ε) t μ = 0 :=
  distribution_eq_zero_of_ae_zero ae_eq_rfl

/-! ### Indicator functions -/

lemma distribution_indicator_eq {s : Set α} :
    distribution (s.indicator f) t μ = μ (s ∩ {x | t < ‖f x‖ₑ}) := by
  rw [distribution]
  congr 1 with x
  by_cases hx : x ∈ s <;> simp [hx]

lemma distribution_indicator_eq_restrict {s : Set α} (hs : NullMeasurableSet s μ) :
    distribution (s.indicator f) t μ = distribution f t (μ.restrict s) := by
  rw [distribution_indicator_eq, distribution_restrict hs, inter_comm]

-- Lemma 1.1.24 of [Ian Tice]
lemma distribution_indicator_le_measure {s : Set α} :
    distribution (s.indicator f) t μ ≤ μ s := by
  rw [distribution_indicator_eq]
  exact measure_mono inter_subset_left

lemma distribution_indicator_const {s : Set α} {a : ε} :
    distribution (s.indicator fun _ ↦ a) t μ = (Iio ‖a‖ₑ).indicator (fun _ ↦ μ s) t := by
  rw [distribution_indicator_eq]
  by_cases ht : t < ‖a‖ₑ <;> simp [ht]

end ESeminormedAddMonoid

section ENorm

variable [ENorm ε]

lemma distribution_const {a : ε} :
    distribution (fun _ : α ↦ a) t μ = (Iio ‖a‖ₑ).indicator (fun _ ↦ μ univ) t := by
  by_cases ht : t < ‖a‖ₑ <;> simp [distribution, ht]

end ENorm

section ESeminormedAddMonoid

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε}

lemma distribution_indicator_setOf_lt_enorm :
    distribution ({x | t < ‖f x‖ₑ}.indicator f) s μ
      = min (distribution f t μ) (distribution f s μ) := by
  rw [distribution_indicator_eq]
  by_cases h : t ≤ s
  · rw [inter_eq_right.mpr (antitone_setOf_lt_enorm h), min_eq_right (distribution_mono_right h)]
    rfl
  · push Not at h
    rw [inter_eq_left.mpr (antitone_setOf_lt_enorm h.le),
      min_eq_left (distribution_mono_right h.le)]
    rfl

lemma distribution_indicator_compl_setOf_lt_enorm (hf : AEStronglyMeasurable f μ)
    (ht : distribution f t μ ≠ ∞) :
    distribution ({x | t < ‖f x‖ₑ}ᶜ.indicator f) s μ
      = distribution f s μ - distribution f t μ := by
  rw [distribution_indicator_eq]
  by_cases h : t ≤ s
  · rw [tsub_eq_zero_of_le (distribution_mono_right h), ← measure_empty (μ := μ)]
    rw [← sdiff_eq_compl_inter, sdiff_eq_empty.mpr (antitone_setOf_lt_enorm h)]
  · push Not at h
    rw [← sdiff_eq_compl_inter,
      measure_sdiff (antitone_setOf_lt_enorm h.le) (nullMeasurableSet_lt_enorm hf) ht]
    rfl

/-! ### Functions with disjoint supports -/

lemma setOf_lt_enorm_subset_support : {x | t < ‖f x‖ₑ} ⊆ f.support := fun x hx hfx ↦ by
  simp [hfx] at hx

lemma setOf_lt_enorm_add_of_disjoint_support (h : Disjoint f.support g.support) :
    {x | t < ‖(f + g) x‖ₑ} = {x | t < ‖f x‖ₑ} ∪ {x | t < ‖g x‖ₑ} := by
  ext x
  simp only [Pi.add_apply, mem_ofPred_eq, mem_union]
  by_cases hxf : x ∈ support f
  · have := disjoint_left.mp h hxf
    simp_all
  · simp_all

lemma distribution_add_of_disjoint_support (h : Disjoint f.support g.support)
    (hg : AEStronglyMeasurable g μ) :
    distribution (f + g) t μ = distribution f t μ + distribution g t μ := by
  rw [distribution, setOf_lt_enorm_add_of_disjoint_support h,
    measure_union₀ (nullMeasurableSet_lt_enorm hg)
      (h.mono setOf_lt_enorm_subset_support setOf_lt_enorm_subset_support).aedisjoint]
  rfl

end ESeminormedAddMonoid

section ENormedAddMonoid

variable [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}

lemma setOf_enorm_pos_eq_support : {x | 0 < ‖f x‖ₑ} = f.support := by
  ext x
  simp [pos_iff_ne_zero]

lemma distribution_zero_eq_measure_support : distribution f 0 μ = μ f.support := by
  rw [distribution, setOf_enorm_pos_eq_support]

end ENormedAddMonoid

section SMul

variable {𝕜 : Type*} [ENorm ε] [ENorm 𝕜] [SMul 𝕜 ε] [ENormSMulClass 𝕜 ε] {f : α → ε}

/-- Scaling a function by `c` rescales the argument of its distribution function by `‖c‖ₑ`. -/
lemma distribution_const_smul {c : 𝕜} (h : ‖c‖ₑ ≠ 0 ∨ t ≠ 0) (h' : ‖c‖ₑ ≠ ∞ ∨ t ≠ ∞) :
    distribution (c • f) t μ = distribution f (t / ‖c‖ₑ) μ :=
  distribution_eq_of_enorm_eq_mul h h' fun x ↦ enorm_smul c (f x)

end SMul

section ENNReal

variable {f : α → ℝ≥0∞}

/-- The distribution function of the supremum of a monotone sequence is the supremum of the
distribution functions. -/
lemma distribution_iSup {fs : ℕ → α → ℝ≥0∞} (hfs : Monotone fs) :
    distribution (fun x ↦ ⨆ n, fs n x) t μ = ⨆ n, distribution (fs n) t μ := by
  simp only [distribution, enorm_eq_self]
  have : Monotone fun n ↦ {x | t < fs n x} := fun _ _ h _ hx ↦ hx.trans_le (hfs h _)
  rw [← this.measure_iUnion]
  congr 1 with x
  simp [lt_iSup_iff]

lemma distribution_div_const {a : ℝ≥0∞} (h : a ≠ ⊤ ∨ t ≠ 0) (h' : a ≠ 0 ∨ t ≠ ⊤) :
    distribution (fun x ↦ f x / a) t μ = distribution f (a * t) μ := by
  rw [distribution_eq_of_enorm_eq_mul (f := f) (c := a⁻¹) (by simpa) (by simpa)
    fun x ↦ by simp [ENNReal.div_eq_inv_mul], ENNReal.div_eq_inv_mul, inv_inv]

end ENNReal

section NormedGroup

variable {E : Type*} [SeminormedAddGroup E]

@[simp]
lemma distribution_norm (f : α → E) : distribution (‖f ·‖) t μ = distribution f t μ := by
  simp [distribution, Real.enorm_of_nonneg, ofReal_norm]

@[simp]
lemma distribution_neg (f : α → E) : distribution (-f) t μ = distribution f t μ := by
  simp [distribution]

variable {𝕜 E₁ E₂ E₃ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

lemma _root_.ContinuousLinearMap.distribution_le {f : α → E₁} {g : α → E₂}
    (L : E₁ →L[𝕜] E₂ →L[𝕜] E₃) :
    distribution (fun x ↦ L (f x) (g x)) (‖L‖ₑ * t * s) μ ≤
    distribution f t μ + distribution g s μ :=
  distribution_mul_le_of_enorm (ae_of_all _ fun x ↦ L.le_opENorm₂ (f x) (g x))

end NormedGroup

end MeasureTheory
