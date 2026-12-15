module

public import Carleson.ToMathlib.ENorm
public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Defs
public import Carleson.ToMathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

noncomputable section

open NNReal ENNReal NormedSpace MeasureTheory Set Filter Topology Function

namespace MeasureTheory

variable {α α' ε ε₁ ε₂ ε₃ 𝕜 E E₁ E₂ E₃ : Type*} {m : MeasurableSpace α} {m : MeasurableSpace α'}
  {p p' q : ℝ≥0∞} {c : ℝ≥0∞}
  {μ : Measure α} {ν : Measure α'} [NontriviallyNormedField 𝕜]
  {t s x y : ℝ≥0∞} {T : (α → ε₁) → (α' → ε₂)}

section ENorm

variable [ENorm ε] {f g g₁ g₂ : α → ε}

section distribution

variable {ε' : Type*} [ENorm ε'] {f : α → ε} {g : α → ε'}

@[gcongr only]
lemma distribution_mono_left (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    distribution f t μ ≤ distribution g t μ := by
  have h₀ : {x | t < ‖f x‖ₑ} \ {x | t < ‖g x‖ₑ} ⊆ {x | ¬‖f x‖ₑ ≤ ‖g x‖ₑ} := fun x ↦ by
    simp_rw [Set.mem_sdiff, mem_ofPred_eq, not_lt, not_le, and_imp]
    intro i₁ i₂; simpa using i₂.trans_lt i₁
  calc
    _ ≤ μ ({x | t < ‖f x‖ₑ} ∩ {x | t < ‖g x‖ₑ})
      + μ ({x | t < ‖f x‖ₑ} \ {x | t < ‖g x‖ₑ}) := measure_le_inter_add_sdiff μ _ _
    _ = μ ({x | t < ‖f x‖ₑ} ∩ {x | t < ‖g x‖ₑ}) := by rw [measure_mono_null h₀ h, add_zero]
    _ ≤ _ := by apply measure_mono; simp

@[gcongr only]
lemma distribution_mono (h₁ : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (h₂ : t ≤ s) :
    distribution f s μ ≤ distribution g t μ :=
  (distribution_mono_left h₁).trans (distribution_mono_right h₂)

end distribution

@[congr]
lemma distribution_congr_ae (h : ∀ᵐ x ∂μ, f x = g x) :
    distribution f t μ = distribution g t μ := by
  apply measure_congr
  filter_upwards [h] with y hy
  rw [hy]

lemma distribution_toReal_le {f : α → ℝ≥0∞} :
    distribution (ENNReal.toReal ∘ f) t μ ≤ distribution f t μ := by
  simp_rw [distribution]
  gcongr with x
  simp [comp_apply, enorm_eq_self]

lemma distribution_toReal_eq {f : α → ℝ≥0∞} (hf : ∀ᵐ x ∂μ, f x ≠ ∞) :
    distribution (ENNReal.toReal ∘ f) t μ = distribution f t μ := by
  refine measure_congr (.set_eq ?_)
  filter_upwards [hf] with x hx
  simp [hx]

lemma distribution_eq_zero_iff {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε} :
    distribution f t μ = 0 ↔ eLpNormEssSup f μ ≤ t := by
  rw [distribution, eLpNormEssSup]
  rw [← compl_compl {x | t < ‖f x‖ₑ}, ← mem_ae_iff, compl_def]
  simp only [mem_ofPred_eq, not_lt]
  constructor
  · intro h
    apply essSup_le_of_ae_le _
    filter_upwards [h] using by simp
  · rw [essSup]
    intro h
    filter_upwards [ENNReal.eventually_le_limsup ..] with x hx using hx.trans h

lemma distribution_eLpNormEssSup : distribution f (eLpNormEssSup f μ) μ = 0 :=
  meas_essSup_lt

-- TODO: make this an iff?
lemma distribution_eq_zero_of_ae_zero_enorm {f : α → ε} (h : enorm ∘ f =ᵐ[μ] 0) :
    distribution f t μ = 0 := by
  unfold distribution
  rw [← nonpos_iff_eq_zero]
  calc _
    _ ≤ μ {x | 0 < ‖f x‖ₑ} := by
      apply measure_mono
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx
      exact pos_of_gt hx
    _ = μ {x | ‖f x‖ₑ ≠ 0} := by
      congr
      ext x
      apply bot_lt_iff_ne_bot
    _ = 0 := by
      exact ae_iff.mp h

lemma support_distribution {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε} :
    (fun t ↦ distribution f t μ).support = Iio (eLpNormEssSup f μ) := by
  ext t
  simp [distribution_eq_zero_iff]

lemma distribution_add_le_of_enorm {A : ℝ≥0∞}
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ A * (‖g₁ x‖ₑ + ‖g₂ x‖ₑ)) :
    distribution f (A * (t + s)) μ ≤ distribution g₁ t μ + distribution g₂ s μ := by
  unfold distribution
  have h₁ : μ ({x | A * (t + s) < ‖f x‖ₑ} \
      ({x | t < ‖g₁ x‖ₑ} ∪ {x | s < ‖g₂ x‖ₑ})) = 0 := by
    apply measure_mono_null ?_ h
    intro x
    simpa using fun h₁ h₂ h₃ ↦ lt_of_le_of_lt (by gcongr) h₁
  calc
    μ {x | A * (t + s) < ‖f x‖ₑ}
      ≤ μ ({x | t < ‖g₁ x‖ₑ} ∪ {x | s < ‖g₂ x‖ₑ}) := measure_mono_ae' h₁
    _ ≤ μ {x | t < ‖g₁ x‖ₑ} + μ {x | s < ‖g₂ x‖ₑ} := measure_union_le _ _

-- TODO: investigate generalising this to enorm classes
-- This requires adding enorm versions of NormOneClass and NormMulClass
lemma distribution_pow (ε : Type*) [SeminormedRing ε] [NormOneClass ε] [NormMulClass ε] (f : α → ε)
    (t : ℝ≥0∞) (μ : Measure α) {n : ℕ} (hn : n ≠ 0) :
    distribution (f ^ n) (t ^ n) μ = distribution f t μ := by
  simp_rw [distribution, Pi.pow_apply]
  refine congrArg μ <| ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_ofPred_eq, enorm_pow (f x) n] at hx; simpa using lt_of_pow_lt_pow_left' n hx
  · rw [mem_ofPred_eq, enorm_pow (f x) n]; exact ENNReal.pow_right_strictMono hn hx

lemma distribution_eq_distribution_prod {ε}
  [ENorm ε] {f : α → ε} {t : ℝ≥0∞}
  {β : Type*} {m' : MeasurableSpace β} {ν : Measure β} [IsProbabilityMeasure ν] :
    distribution f t μ = distribution (fun x : α × β ↦ f x.1) t (μ.prod ν) := by
  unfold distribution
  have : {x : α × β | t < ‖f x.1‖ₑ} = {x | t < ‖f x‖ₑ} ×ˢ Set.univ := by
    ext ⟨x, y⟩
    rw [Set.mem_prod]
    simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]

lemma distribution_add_le {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε} :
    distribution (f + g) (t + s) μ ≤ distribution f t μ + distribution g s μ :=
  calc
    _ ≤ μ ({x | t < ‖f x‖ₑ} ∪ {x | s < ‖g x‖ₑ}) := by
      refine measure_mono fun x h ↦ ?_
      simp only [mem_union, mem_ofPred_eq, Pi.add_apply] at h ⊢
      contrapose! h
      exact (enorm_add_le _ _).trans (add_le_add h.1 h.2)
    _ ≤ _ := measure_union_le _ _

lemma distribution_eq_zero_of_ae_zero {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε}
  (h : f =ᵐ[μ] 0) :
    distribution f t μ = 0 := by
  apply distribution_eq_zero_of_ae_zero_enorm
  filter_upwards [h] with x hx using (by simp [hx])

@[simp] lemma distribution_zero {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] :
    distribution (0 : α → ε) t μ = 0 := by
  apply distribution_eq_zero_of_ae_zero ae_eq_rfl

lemma distribution_indicator_eq {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε}
  {X : Set α} :
    distribution (X.indicator f) x μ = μ (X ∩ superlevelSet f x) := by
  unfold distribution superlevelSet
  congr 1
  ext y
  unfold Set.indicator
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  split_ifs with hy <;> simp [hy]

-- Lemma 1.1.24 of [Ian Tice]
lemma distribution_indicator_le_measure {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
  {f : α → ε} {X : Set α} :
    distribution (X.indicator f) x μ ≤ μ X := by
  rw [distribution_indicator_eq]
  gcongr
  simp

lemma superlevelSet_const {a : ε} :
    superlevelSet (const α a) t = if t < ‖a‖ₑ then univ else ∅ := by
  unfold superlevelSet
  split_ifs with ht <;> simp [ht]

lemma distribution_indicator_const {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {s : Set α} {a : ε} :
    distribution (s.indicator (Function.const α a)) t μ = (Set.Iio ‖a‖ₑ).indicator (fun _ ↦ μ s) t := by
  rw [distribution_indicator_eq, superlevelSet_const]
  unfold indicator
  simp only [mem_Iio]
  split_ifs with ht <;> simp

lemma distribution_const {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {a : ε} :
    distribution (Function.const α a) t μ = (Set.Iio ‖a‖ₑ).indicator (fun _ ↦ μ univ) t := by
  rw [← indicator_univ (Function.const α a), distribution_indicator_const]

lemma distribution_indicator_superlevelSet {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} {t : ℝ≥0∞} :
    distribution ((superlevelSet f t).indicator f) x μ
      = min (distribution f t μ) (distribution f x μ) := by
  rw [distribution_indicator_eq]
  by_cases h : t ≤ x
  · rw [inter_eq_right.mpr (superlevelSet_antitone h), min_eq_right (distribution_mono_right h)]
    rfl
  · push Not at h
    rw [inter_eq_left.mpr (superlevelSet_antitone h.le), min_eq_left (distribution_mono_right h.le)]
    rfl

lemma distribution_indicator_superlevelSet_compl {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) {t : ℝ≥0∞} (ht : distribution f t μ ≠ ∞) :
    distribution ((superlevelSet f t)ᶜ.indicator f) x μ
      = distribution f x μ - distribution f t μ := by
  rw [distribution_indicator_eq]
  by_cases h : t ≤ x
  · rw [tsub_eq_zero_of_le (distribution_mono_right h), ← measure_empty (μ := μ)]
    rw [← sdiff_eq_compl_inter, sdiff_eq_empty.mpr (superlevelSet_antitone h)]
  · push Not at h
    rw [← sdiff_eq_compl_inter,
      measure_sdiff (superlevelSet_antitone h.le) (nullMeasurableSet_superlevelSet hf) ht]
    rfl

lemma distribution_add {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε}
  (h : Disjoint (Function.support f) (Function.support g)) (hg : AEStronglyMeasurable g μ) :
    distribution (f + g) t μ = distribution f t μ + distribution g t μ := by
  unfold distribution
  rw [← measure_union₀]
  · congr 1
    ext x
    simp only [Pi.add_apply, mem_ofPred_eq, mem_union]
    by_cases hxf : x ∈ support f
    · have := disjoint_left.mp h hxf
      simp_all
    · simp_all
  · apply nullMeasurableSet_lt aemeasurable_const hg.enorm
  · apply Disjoint.aedisjoint
    apply disjoint_of_subset _ _ h
    · intro x
      simp only [mem_ofPred_eq, mem_support, ne_eq]
      intro h'
      have := LT.lt.ne_bot h'
      rw [ENNReal.bot_eq_zero] at this
      contrapose this
      rw [this, enorm_zero]
    · intro x
      simp only [mem_ofPred_eq, mem_support, ne_eq]
      intro h'
      have := LT.lt.ne_bot h'
      rw [ENNReal.bot_eq_zero] at this
      contrapose this
      rw [this, enorm_zero]

lemma superlevelSet_zero_eq_support {ε} [TopologicalSpace ε] [ENormedAddCommMonoid ε] {f : α → ε} :
    superlevelSet f 0 = f.support := by
  unfold superlevelSet Function.support
  simp

lemma distribution_zero_eq_measure_support {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} :
    distribution f 0 μ = μ f.support := by
  unfold distribution support
  congr with x
  simp

lemma distribution_const_smul {f : α → ℝ≥0∞}
  {a : ℝ≥0∞} (h : a ≠ 0 ∨ t ≠ 0) (h' : a ≠ ⊤ ∨ t ≠ ⊤) :
    distribution (a • f) t μ = distribution f (t / a) μ := by
  unfold distribution
  congr with x
  simp only [Pi.smul_apply, smul_eq_mul, enorm_eq_self]
  rw [mul_comm]
  apply (ENNReal.div_lt_iff h h').symm

end ENorm

section SMul

variable {ε' : Type*} [TopologicalSpace ε'] [ESeminormedAddCommMonoid ε'] [SMul ℝ≥0 ε']
  [ENormSMulClass ℝ≥0 ε']

-- TODO: this lemma and its primed version could be unified using a `NormedSemifield` typeclass
-- (which includes NNReal and normed fields like ℝ and ℂ), i.e. assuming 𝕜 is a normed semifield.
-- Investigate if this is worthwhile when upstreaming this to mathlib.
lemma distribution_smul_left {f : α → ε'} {c : ℝ≥0} (hc : c ≠ 0) :
    distribution (c • f) t μ = distribution f (t / ‖c‖ₑ) μ := by
  have h₀ : ‖c‖ₑ ≠ 0 := by
    have : ‖c‖ₑ = ‖(c : ℝ≥0∞)‖ₑ := rfl
    rw [this, enorm_ne_zero]
    exact ENNReal.coe_ne_zero.mpr hc
  unfold distribution
  congr with x
  simp only [Pi.smul_apply]
  rw [← @ENNReal.mul_lt_mul_iff_left (t / ‖c‖ₑ) _ (‖c‖ₑ) h₀ coe_ne_top,
    enorm_smul _, ENNReal.div_mul_cancel h₀ coe_ne_top, mul_comm]

variable [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [NormSMulClass 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [MulActionWithZero 𝕜 E'] [NormSMulClass 𝕜 E']

lemma distribution_smul_left' {f : α → E} {c : 𝕜} (hc : c ≠ 0) :
    distribution (c • f) t μ = distribution f (t / ‖c‖ₑ) μ := by
  have h₀ : ‖c‖ₑ ≠ 0 := enorm_ne_zero.mpr hc
  unfold distribution
  congr with x
  simp only [Pi.smul_apply]
  rw [← @ENNReal.mul_lt_mul_iff_left (t / ‖c‖ₑ) _ (‖c‖ₑ) h₀ coe_ne_top,
    enorm_smul _, mul_comm, ENNReal.div_mul_cancel h₀ coe_ne_top]

end SMul

lemma distribution_mul {f : α → ℝ≥0∞}
  {a : ℝ≥0∞} (h : a ≠ ⊤ ∨ t ≠ 0) (h' : a ≠ 0 ∨ t ≠ ⊤) :
    distribution f (a * t) μ = distribution (fun x ↦ f x / a) t μ := by
  have : a * t = t / (a⁻¹) := by
    rw [ENNReal.div_eq_inv_mul, inv_inv]
  rw [this, ← distribution_const_smul (by simpa) (by simpa)]
  congr with x
  simp [ENNReal.div_eq_inv_mul]

section NormedGroup

variable [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

lemma _root_.ContinuousLinearMap.distribution_le {f : α → E₁} {g : α → E₂} (L : E₁ →L[𝕜] E₂ →L[𝕜] E₃) :
    distribution (fun x ↦ L (f x) (g x)) (‖L‖ₑ * t * s) μ ≤
    distribution f t μ + distribution g s μ := by
  have h₀ : {x | ‖L‖ₑ * t * s < ‖(fun x ↦ (L (f x)) (g x)) x‖ₑ} ⊆
      {x | t < ‖f x‖ₑ} ∪ {x | s < ‖g x‖ₑ} := fun z hz ↦ by
    simp only [mem_union, mem_ofPred_eq] at hz ⊢
    contrapose! hz
    calc
      ‖(L (f z)) (g z)‖ₑ ≤ ‖L‖ₑ * ‖f z‖ₑ * ‖g z‖ₑ := by calc
          _ ≤ ‖L (f z)‖ₑ * ‖g z‖ₑ := ContinuousLinearMap.le_opENorm (L (f z)) (g z)
          _ ≤ ‖L‖ₑ * ‖f z‖ₑ * ‖g z‖ₑ :=
            mul_le_mul' (ContinuousLinearMap.le_opENorm L (f z)) (by rfl)
      _ ≤ _ := mul_le_mul' (mul_le_mul_right hz.1 ‖L‖ₑ) hz.2
  calc
    _ ≤ μ ({x | t < ‖f x‖ₑ} ∪ {x | s < ‖g x‖ₑ}) := measure_mono h₀
    _ ≤ _ := measure_union_le _ _

end NormedGroup

end MeasureTheory
