module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Defs
public import Carleson.ToMathlib.MeasureTheory.Measure.NNReal

@[expose] public section

noncomputable section

-- Upstreaming status: Needs significant clean-up (refactoring, code style, extracting lemmas etc.)

open scoped NNReal ENNReal

variable {α ε ε' : Type*} {m : MeasurableSpace α}

namespace MeasureTheory


section rearrangement
variable [ENorm ε] [ENorm ε']

/-! # Basic properties of the decreasing rearrangement -/

variable {f : α → ε} {g : α → ε'} {μ : Measure α} {x y : ℝ≥0∞}

lemma rearrangement_zero_of_ae_enorm_zero (h : enorm ∘ f =ᵐ[μ] 0) :
    rearrangement f x μ = 0 := by
  unfold rearrangement
  simp_rw [distribution_zero_of_ae_enorm_zero h]
  simp

lemma rearrangement_eq_zero_of_ae_zero {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε}
  (h : f =ᵐ[μ] 0) :
    rearrangement f x μ = 0 := by
  apply rearrangement_zero_of_ae_enorm_zero
  filter_upwards [h] with x hx using (by simp [hx])

@[simp] lemma rearrangement_zero {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] :
    rearrangement (0 : α → ε) x μ = 0 := by
  apply rearrangement_eq_zero_of_ae_zero ae_eq_rfl

@[gcongr only] lemma rearrangement_mono_enorm_ae (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    rearrangement f x μ ≤ rearrangement g x μ := by
  apply sInf_le_sInf
  exact fun σ hσ => (distribution_mono_enorm_ae h).trans hσ

@[gcongr only] lemma rearrangement_mono (h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) (h2 : x ≤ y) :
    rearrangement f y μ ≤ rearrangement g x μ :=
  le_trans (rearrangement_mono_right h2) (rearrangement_mono_enorm_ae h1)

lemma rearrangement_congr_distribution {β : Type*}
  {m' : MeasurableSpace β} {ν : Measure β} {g : β → ε'} {t : ℝ≥0∞}
  (h : ∀ ⦃s⦄, distribution f s μ = distribution g s ν) :
    rearrangement f t μ = rearrangement g t ν := by
  unfold rearrangement
  simp_rw [h]

@[simp]
lemma distribution_rearrangement {f : α → ε} {μ : Measure α} {t : ℝ≥0∞} :
    distribution (rearrangement f · μ) t volume = distribution f t μ := by
  unfold distribution
  simp only [enorm_eq_self]
  have : {x | t < rearrangement f x μ} = Set.Iio (distribution f t μ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    exact lt_rearrangement_iff_lt_distribution
  rw [this, ENNReal.volume_Iio]
  rfl

@[simp]
lemma support_rearrangement {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε} :
    (rearrangement f · μ).support = Set.Iio (μ f.support) := by
  ext x
  simp only [Function.mem_support, ne_eq, Set.mem_Iio]
  rw [← distribution_zero_eq_measure_support, ← lt_rearrangement_iff_lt_distribution]
  simp

lemma ae_eq_zero_of_rearrangement_ae_eq_zero {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (h : (fun t ↦ rearrangement f t μ) =ᵐ[volume] 0) :
    f =ᵐ[μ] 0 := by
  change volume (rearrangement f · μ).support = 0 at h
  rw [support_rearrangement, ENNReal.volume_Iio] at h
  exact h

-- Lemma 1.1.22 of [Ian Tice]
lemma continuousWithinAt_rearrangement :
    ContinuousWithinAt (rearrangement f · μ) (Set.Ici x) x := by
  apply tendsto_order.2 ⟨ fun y hy => _, fun y hy => _ ⟩
  · intro y hy
    have := lt_rearrangement_iff_lt_distribution.mp hy;
    rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds this] with b hb hb' using by simpa using lt_rearrangement_iff_lt_distribution.mpr hb
  · intro y hy
    apply Filter.eventually_of_mem self_mem_nhdsWithin
    intro b hb
    exact lt_of_le_of_lt (rearrangement_mono_right hb) hy

lemma rearrangement_comp_fst {ε}
  [ENorm ε] {f : α → ε} {t : ℝ≥0∞}
  {β : Type*} {m' : MeasurableSpace β} {ν : Measure β} [IsProbabilityMeasure ν] :
    rearrangement f t μ = rearrangement (fun x : α × β ↦ f x.1) t (μ.prod ν) := by
  apply rearrangement_congr_distribution
  intro s
  rw [distribution_comp_fst, measure_univ, mul_one]

-- Lemma 1.1.24 of [Ian Tice]
lemma rearrangement_indicator_le {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f : α → ε}
  {X : Set α} :
    rearrangement (X.indicator f) x μ ≤
      Set.indicator (Set.Iio (μ X)) (rearrangement f · μ) x := by
  rw [rearrangement_le_iff_distribution_le]
  rw [Set.indicator_apply]
  split_ifs with hx
  · apply (distribution_mono_enorm_ae _).trans distribution_rearrangement_le
    filter_upwards
    intro a
    unfold Set.indicator
    split_ifs <;> simp
  · simp only [Set.mem_Iio, not_lt] at hx
    exact distribution_indicator_le_measure.trans hx

@[simp]
lemma rearrangement_indicator_const {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {s : Set α} {a : ε} :
  rearrangement (s.indicator (Function.const _ a)) x μ
    = ((Set.Iio (μ s)).indicator (Function.const _ ‖a‖ₑ) x) := by
  unfold rearrangement
  simp_rw [← Function.const_def, distribution_indicator_const]
  unfold Set.indicator
  simp only [Set.mem_Iio]
  split_ifs with h
  · apply le_antisymm
    · apply sInf_le
      simp
    · apply le_sInf
      simp only [Set.mem_ofPred_eq]
      intro b hb
      contrapose! hb
      rwa [ite_eq_left_of_eq_true]
      simpa
  · rw [← ENNReal.bot_eq_zero, eq_bot_iff]
    apply sInf_le
    simp only [not_lt, bot_eq_zero', Set.mem_ofPred_eq] at *
    split_ifs
    · assumption
    · simp

lemma rearrangement_const_smul {f : α → ℝ≥0∞} {a : ℝ≥0∞} :
    rearrangement (a • f) x μ = a * rearrangement f x μ := by
  by_cases a_zero : a = 0
  · rw [a_zero]
    simp
  by_cases a_top : a = ⊤
  · have : ∞ • f = f.support.indicator (Function.const _ ∞) := by
      ext x
      unfold Set.indicator Function.support
      split_ifs with h
      · simp [ENNReal.top_mul h]
      · simp_all
    rw [a_top, this, rearrangement_indicator_const, ← distribution_zero_eq_measure_support]
    unfold Set.indicator
    simp only [Set.mem_Iio, enorm_eq_self, Function.const_apply]
    split_ifs with hx
    · rw [ENNReal.top_mul]
      rw [← lt_rearrangement_iff_lt_distribution] at hx
      exact hx.ne'
    · push Not at hx
      rw [← rearrangement_le_iff_distribution_le, nonpos_iff_eq_zero] at hx
      rw [hx, mul_zero]
  apply le_antisymm
  · apply sInf_le
    simp only [Set.mem_ofPred_eq]
    rw [distribution_const_smul (Or.inl (by simpa)) (Or.inl (by simpa)), enorm_eq_self,
      mul_div_assoc, ENNReal.mul_div_cancel a_zero a_top]
    apply distribution_rearrangement_le
  · apply le_sInf
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    rw [distribution_const_smul (Or.inl (by simpa)) (Or.inl (by simpa)), enorm_eq_self] at hs
    calc _
      _ ≤ a * rearrangement f (distribution f (s / a) μ) μ := by gcongr
      _ ≤ a * (s / a) := by
        gcongr
        apply rearrangement_distribution_le
      _ = s := ENNReal.mul_div_cancel a_zero a_top

lemma rearrangement_indicator_setOf_lt_enorm {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} {t : ℝ≥0∞} :
    rearrangement ({y | t < ‖f y‖ₑ}.indicator f) x μ
      = {y | t < ‖rearrangement f y μ‖ₑ}.indicator (rearrangement f · μ) x := by
  rw [rearrangement]
  simp_rw [distribution_indicator_setOf_lt_enorm]
  simp only [inf_le_iff]
  unfold Set.indicator
  simp only [enorm_eq_self, Set.mem_ofPred_eq]
  split_ifs with h
  · rw [lt_rearrangement_iff_lt_distribution] at h
    unfold rearrangement
    congr with σ
    simp [h]
  · push Not at h
    rw [rearrangement_le_iff_distribution_le] at h
    simp [h]

lemma rearrangement_indicator_compl_setOf_lt_enorm {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) {t : ℝ≥0∞} (ht : distribution f t μ ≠ ∞) :
    rearrangement ({y | t < ‖f y‖ₑ}ᶜ.indicator f) x μ
      = rearrangement f (x + distribution f t μ) μ := by
  rw [rearrangement]
  simp_rw [distribution_indicator_compl_setOf_lt_enorm hf ht, tsub_le_iff_right]
  rfl

lemma measure_enorm_eq_eq_volume_rearrangement_eq {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) {a : ℝ≥0∞}
  (ha : distribution f a μ ≠ ∞) (h : μ {x | ‖f x‖ₑ = a} = ⊤) :
    volume {x | rearrangement f x μ = a} = ⊤ := by
  rw [← top_le_iff]
  calc _
    _ ≤ volume {x | rearrangement f (x + distribution f a μ) μ = a} := by
      simp_rw [← rearrangement_indicator_compl_setOf_lt_enorm hf ha]
      rw [← ENNReal.volume_Iio (a := ∞)]
      gcongr
      intro x hx
      simp only [Set.mem_Iio, Set.mem_ofPred_eq] at *
      apply le_antisymm
      · rw [rearrangement_le_iff_distribution_le]
        have :  distribution ({y | a < ‖f y‖ₑ}ᶜ.indicator f) a μ = 0 := by
          unfold distribution Set.indicator
          rw [← measure_empty (μ := μ)]
          congr 1
          ext x
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Set.mem_empty_iff_false,
            iff_false]
          split_ifs
          · assumption
          · simp
        rw [this]
        simp
      · unfold rearrangement
        apply le_sInf
        intro b
        simp only [Set.mem_ofPred_eq]
        contrapose!
        intro hb
        unfold distribution
        apply hx.trans_le
        rw [← h]
        gcongr with x
        intro hfa
        unfold Set.indicator
        split_ifs with h
        · rwa [hfa]
        · simp at h
          order
    _ = Measure.map (· + distribution f a μ) volume {x | rearrangement f x μ = a} := by
      rw [Measure.map_apply (by measurability) (by measurability)]
      congr
    _ ≤ volume {x | rearrangement f x μ = a} := by
      apply ENNReal.volume_map_add_right_le_self ha (by measurability)

lemma rearrangement_add_le {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε} :
    rearrangement (f + g) (x + y) μ ≤ rearrangement f x μ + rearrangement g y μ := by
  apply csInf_le'
  apply le_trans distribution_add_le
  exact add_le_add distribution_rearrangement_le distribution_rearrangement_le

-- Lemma 1.1.22 of [Ian Tice]
lemma iSup_rearrangement_eq_rearrangement_zero :
    ⨆ t > 0, rearrangement f t μ = rearrangement f 0 μ := by
  have h := continuousWithinAt_rearrangement (x := 0) (f := f) (μ := μ)
  rw [← continuousWithinAt_Ioi_iff_Ici] at h
  rw [iSup_eq_of_forall_le_of_forall_lt_exists_gt]
  · intro i
    simp only [gt_iff_lt, iSup_le_iff]
    intro hi
    exact rearrangement_mono_right hi.le
  · intro w hw
    have := (h.eventually (lt_mem_nhds hw)).and self_mem_nhdsWithin
    obtain ⟨t, ht₁, ht₂⟩ := this.exists
    use t
    aesop

-- Lemma 1.1.22 of [Ian Tice]
lemma rearrangement_zero_eq_eLpNormEssSup :
    rearrangement f 0 μ = eLpNormEssSup f μ  := by
  unfold eLpNormEssSup essSup rearrangement distribution
  simp [Filter.limsup_eq, ae_iff]

end rearrangement

end MeasureTheory
