module

public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Basic
public import Carleson.ToMathlib.MeasureTheory.Integral.Layercake
public import Carleson.ToMathlib.MeasureTheory.Measure.NoAtoms.Haar
public import Carleson.ToMathlib.MeasureTheory.Measure.NoAtoms.Prod
public import Carleson.ToMathlib.Data.ENNReal
public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Equimeasurable

@[expose] public section

noncomputable section

-- Upstreaming status: Needs significant clean-up (refactoring, code style, extracting lemmas etc.)

open scoped NNReal ENNReal

variable {α ε ε' : Type*} {m : MeasurableSpace α}

namespace MeasureTheory


section rearrangement
variable [ENorm ε] [ENorm ε']

/-! # Integrals of the decreasing rearrangement over initial segments -/

variable {f : α → ε} {g : α → ε'} {μ : Measure α} {x y : ℝ≥0∞}

-- Lemma 1.1.24 of [Ian Tice]
lemma setLIntegral_enorm_le_setLIntegral_Iio_rearrangement {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {X : Set α} (hX : MeasurableSet X) :
    ∫⁻ x in X, ‖f x‖ₑ ∂μ ≤
      ∫⁻ t in (Set.Iio (μ X)), rearrangement f t μ := by
  rw [← lintegral_indicator hX, ← lintegral_indicator measurableSet_Iio]
  have : (fun x ↦ ‖f x‖ₑ) = enorm ∘ f := by
    ext x
    simp only [Function.comp_apply]
  rw [this, Set.indicator_comp_of_zero enorm_zero]
  simp only [Function.comp_apply]
  rw [← lintegral_rearrangement (by measurability)]
  gcongr with t
  exact rearrangement_indicator_le

lemma setLIntegral_Iio_rearrangement_eq_lintegral_min {f : α → ε} {t : ℝ≥0∞} :
    ∫⁻ s in Set.Iio t, rearrangement f s μ = ∫⁻ s, min (distribution f s μ) t := by
  rw [lintegral_eq_lintegral_distribution _ (by fun_prop)]
  congr with s
  unfold distribution
  simp only [enorm_eq_self, measurableSet_Iio, Measure.restrict_apply']
  simp_rw [lt_rearrangement_iff_lt_distribution, Set.Iio_def, Set.Iio_inter_Iio]
  rw [ENNReal.volume_Iio]
  rfl

lemma setLIntegral_Iio_distribution_rearrangement {ε} [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {t : ℝ≥0∞} :
    ∫⁻ s in Set.Iio (distribution f t μ), rearrangement f s μ = ∫⁻ x in {y | t < ‖f y‖ₑ}, ‖f x‖ₑ ∂μ := by
  rw [setLIntegral_Iio_rearrangement_eq_lintegral_min,
    setLIntegral_eq_lintegral_measure_inter hf.enorm (nullMeasurableSet_lt measurable_const.aemeasurable hf.enorm)]
  congr with s
  rw [← antitone_distribution.map_max]
  unfold distribution
  congr 1
  ext x
  aesop

--Theorem 4.17 in https://doi.org/10.1007/978-3-319-30034-4
lemma setLIntegral_Iio_rearrangement_eq_iSup {ε} [TopologicalSpace ε] [ContinuousENorm ε] [NoAtoms' μ] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {t : ℝ≥0∞} :
    ∫⁻ s in Set.Iio t, rearrangement f s μ
      = ⨆ (E : Set α) (_ : NullMeasurableSet E μ) (_ : μ E ≤ t), ∫⁻ x in E, ‖f x‖ₑ ∂μ := by
  rw [setLIntegral_Iio_rearrangement_eq_lintegral_min]
  apply le_antisymm
  · by_cases h_zero : rearrangement f t μ = 0
    · rw [← ENNReal.bot_eq_zero, ← le_bot_iff, rearrangement_le_iff_distribution_le, ENNReal.bot_eq_zero] at h_zero
      apply le_iSup_of_le {y | 0 < ‖f y‖ₑ}
      apply le_iSup_of_le (nullMeasurableSet_lt_enorm hf)
      apply le_iSup_of_le h_zero
      rw [setLIntegral_enorm_eq_lintegral_measure_inter hf (nullMeasurableSet_lt_enorm hf)]
      gcongr with s
      apply min_le_of_left_le
      unfold distribution
      gcongr
      intro x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      intro hs
      simp only [hs, and_true]
      apply hs.trans_le'
      simp
    rw [← ENNReal.bot_eq_zero, ← le_bot_iff, not_le, ENNReal.bot_eq_zero] at h_zero
    have : ∀ a < rearrangement f t μ,
      ∫⁻ s in (Set.Ioo a (rearrangement f t μ))ᶜ, min (distribution f s μ) t
        ≤ ⨆ E, ⨆ (_ : NullMeasurableSet E μ), ⨆ (_ : μ E ≤ t), ∫⁻ (x : α) in E, ‖f x‖ₑ ∂μ := by
      intro a ha
      have : ∃ E, NullMeasurableSet E μ∧ {y | rearrangement f t μ < ‖f y‖ₑ} ⊆ E ∧
          E ⊆ {y | a < ‖f y‖ₑ} ∧ μ E = t := by
        have lb := distribution_rearrangement_le (f := f) (μ := μ) (x := t)
        rw [distribution] at lb
        have ub : t ≤ μ {y | a < ‖f y‖ₑ} := by
          rw [lt_rearrangement_iff_lt_distribution] at ha
          exact ha.le
        apply NoAtoms'.exists_nullmeasurable_between_measure_eq (nullMeasurableSet_lt_enorm hf)
          (nullMeasurableSet_lt_enorm hf) (antitone_setOf_lt_enorm ha.le) lb ub
      rcases this with ⟨E, measE, hE, hE', hμE⟩
      apply le_iSup_of_le E
      apply le_iSup_of_le measE
      apply le_iSup_of_le hμE.le
      rw [setLIntegral_enorm_eq_lintegral_measure_inter hf measE, ← lintegral_indicator measurableSet_Ioo.compl]
      gcongr with s
      unfold Set.indicator
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
      split_ifs with h
      rotate_left
      · simp
      by_cases! h' : distribution f s μ ≤ t
      · rw [min_eq_left h']
        rw [← rearrangement_le_iff_distribution_le] at h'
        unfold distribution
        gcongr
        rw [Set.inter_eq_right.mpr]
        apply hE.trans'
        intro x hx
        simp only [Set.mem_ofPred_eq] at *
        exact hx.trans_le' h'
      · have has : s ≤ a := by
          rw [rearrangement_le_iff_distribution_le] at h
          contrapose! h
          exact ⟨h, h'⟩
        rw [min_eq_right h'.le, ← hμE]
        gcongr
        rw [Set.inter_eq_left.mpr]
        apply hE'.trans
        simp only [Set.ofPred_subset_ofPred]
        exact fun a_2 a_3 ↦ Std.lt_of_le_of_lt has a_3
    rcases exists_seq_strictMono_tendsto' h_zero with ⟨a, mono_a, ha, a_tendsto⟩
    calc _
      _ = ⨆ n, ∫⁻ (s : ℝ≥0∞), (Set.Ioo (a n) (rearrangement f t μ))ᶜ.indicator (fun s ↦ min (distribution f s μ) t) s := by
        rw [← lintegral_iSup]
        rotate_left
        · intro n
          measurability
        · intro n m hmn
          simp only
          gcongr
          exact mono_a.monotone hmn
        congr with s
        rw [← iSup_apply, Set.iSup_indicator ENNReal.bot_eq_zero monotone_const]
        rotate_left
        · intro n m hmn
          simp only [compl_le_compl_iff_le]
          gcongr
          exact mono_a.monotone hmn
        have : Set.univ = ⋃ n, (Set.Ioo (a n) (rearrangement f t μ))ᶜ := by
          ext x
          simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt,
            true_iff]
          rw [tendsto_order] at a_tendsto
          have a_tendsto := a_tendsto.1
          contrapose! a_tendsto
          use x, (a_tendsto 0).2
          apply Filter.Frequently.of_forall
          exact fun n ↦ (a_tendsto n).1.le
        rw [← this]
        simp
      _ ≤ _ := by
        apply iSup_le
        intro n
        rw [lintegral_indicator measurableSet_Ioo.compl]
        exact this (a n) (ha n).2
  · simp only [iSup_le_iff]
    intro E measE hμE
    rw [setLIntegral_enorm_eq_lintegral_measure_inter hf measE]
    gcongr with s
    apply le_min
    · unfold distribution
      gcongr
      exact Set.inter_subset_right
    · apply hμE.trans'
      gcongr
      exact Set.inter_subset_left

lemma setLIntegral_Iio_rearrangement_eq_iSup' {ε} [TopologicalSpace ε] [ContinuousENorm ε] [NoAtoms' μ] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {t : ℝ≥0∞} :
    ∫⁻ s in Set.Iio t, rearrangement f s μ = ⨆ (E : Set α) (_ : NullMeasurableSet E μ ∧ μ E ≤ t), ∫⁻ x in E, ‖f x‖ₑ ∂μ := by
  rw [setLIntegral_Iio_rearrangement_eq_iSup hf]
  congr with E
  rw [iSup_and']

--Remark 4.18 in https://doi.org/10.1007/978-3-319-30034-4
lemma setLIntegral_Iio_rearrangement_add_le [SigmaFinite μ] {ε}
  [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α → ε}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) {t : ℝ≥0∞} :
      ∫⁻ (s : ℝ≥0∞) in Set.Iio t, rearrangement (f + g) s μ
        ≤ (∫⁻ (s : ℝ≥0∞) in Set.Iio t, rearrangement f s μ)
          + ∫⁻ (s : ℝ≥0∞) in Set.Iio t, rearrangement g s μ := by
  wlog na : NoAtoms' μ
  · -- This is a nice trick to get rid of the `NoAtoms` assumption
    let ν := @volume unitInterval
    simp_rw [← rearrangement_comp_fst (ν := ν) (f := f),
            ← rearrangement_comp_fst (ν := ν) (f := g),
            ← rearrangement_comp_fst (ν := ν) (f := f + g)]
    have h : (fun (x : α × unitInterval) ↦ (f + g) x.1)
        = (fun (x : α × unitInterval) ↦ f x.1) + (fun (x : α × unitInterval) ↦ g x.1) := by
      ext x
      simp
    rw [h]
    have na : NoAtoms' (μ.prod ν) := by infer_instance
    exact this hf.comp_fst hg.comp_fst na
  rw [setLIntegral_Iio_rearrangement_eq_iSup' (hf.add hg), setLIntegral_Iio_rearrangement_eq_iSup' hf, setLIntegral_Iio_rearrangement_eq_iSup' hg]
  calc _
    _ ≤ ⨆ E, ⨆ (_ : NullMeasurableSet E μ ∧ μ E ≤ t), ∫⁻ (x : α) in E, ‖f x‖ₑ + ‖g x‖ₑ ∂μ := by
      gcongr
      apply enorm_add_le
    _ = ⨆ E, ⨆ (_ : NullMeasurableSet E μ ∧ μ E ≤ t), (∫⁻ (x : α) in E, ‖f x‖ₑ ∂μ) + ∫⁻ (x : α) in E, ‖g x‖ₑ ∂μ := by
      congr with E
      congr with hE
      apply lintegral_add_left'
      fun_prop
    _ ≤ (⨆ E, ⨆ (_ : NullMeasurableSet E μ ∧ μ E ≤ t), ∫⁻ (x : α) in E, ‖f x‖ₑ ∂μ)
        + (⨆ E, ⨆ (_ : NullMeasurableSet E μ ∧ μ E ≤ t), ∫⁻ (x : α) in E, ‖g x‖ₑ ∂μ) := by
      exact ENNReal.biSup_add_le_add_biSup (s := {E | NullMeasurableSet E μ ∧ μ E ≤ t})

end rearrangement

end MeasureTheory
