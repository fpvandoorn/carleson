module

public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Basic
public import Carleson.ToMathlib.MeasureTheory.Integral.Layercake
public import Carleson.ToMathlib.MeasureTheory.Measure.NoAtoms.Haar
public import Carleson.ToMathlib.MeasureTheory.Measure.NoAtoms.Prod

/-!
# Integrals of the decreasing rearrangement over initial segments

This file studies `∫⁻ s in Set.Iio t, rearrangement f s μ`, the integral of `f^*` over `[0, t)`.

## Main results

* `setLIntegral_Iio_rearrangement_eq_lintegral_min`,
  `setLIntegral_Iio_rearrangement_eq_rearrangement_mul_add_setLIntegral_Ici_distribution`: formulas
  in terms of the distribution function.
* `setLIntegral_enorm_le_setLIntegral_Iio_rearrangement`: `∫⁻ x in E, ‖f x‖ₑ ∂μ` is at most the
  integral of `f^*` over `[0, μ E)`.
* `setLIntegral_Iio_rearrangement_eq_iSup`: if `μ` has no atoms, the integral of `f^*` over
  `[0, t)` is the supremum of `∫⁻ x in E, ‖f x‖ₑ ∂μ` over all sets `E` of measure at most `t`.
* `setLIntegral_Iio_rearrangement_add_le`: subadditivity of `f ↦ ∫⁻ s in Set.Iio t, f^*(s)` for
  σ-finite `μ`.
-/

-- Upstreaming status: uses the repository's `NoAtoms'`; to be aligned with the reworked atoms API
-- once that is in mathlib.

@[expose] public section

noncomputable section

open ENNReal

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α} {μ : Measure α} {t : ℝ≥0∞}

section ENorm

variable [ENorm ε] {f : α → ε}

lemma setLIntegral_Iio_rearrangement_eq_lintegral_min :
    ∫⁻ s in Set.Iio t, rearrangement f s μ = ∫⁻ s, min (distribution f s μ) t := by
  rw [lintegral_eq_lintegral_distribution _ (by fun_prop)]
  congr with s
  simp only [distribution, enorm_eq_self, measurableSet_Iio, Measure.restrict_apply']
  simp_rw [lt_rearrangement_iff_lt_distribution, Set.Iio_def, Set.Iio_inter_Iio]
  rw [ENNReal.volume_Iio]
  rfl

/-- `∫₀ᵗ f^* = f^*(t) * t + ∫_{f^*(t)}^∞ d_f`. -/
lemma setLIntegral_Iio_rearrangement_eq_rearrangement_mul_add_setLIntegral_Ici_distribution :
    ∫⁻ s in Set.Iio t, rearrangement f s μ
      = rearrangement f t μ * t + ∫⁻ s in Set.Ici (rearrangement f t μ), distribution f s μ := by
  rw [setLIntegral_Iio_rearrangement_eq_lintegral_min,
    ← lintegral_add_compl (fun s ↦ min (distribution f s μ) t) measurableSet_Iio, Set.compl_Iio,
    setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ t)
      fun s hs ↦ min_eq_right (lt_rearrangement_iff_lt_distribution.mp hs).le,
    setLIntegral_congr_fun measurableSet_Ici (g := (distribution f · μ))
      fun s hs ↦ min_eq_left (rearrangement_le_iff_distribution_le.mp hs),
    setLIntegral_const, ENNReal.volume_Iio, mul_comm]

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

lemma setLIntegral_Iio_distribution_rearrangement (hf : AEStronglyMeasurable f μ) :
    ∫⁻ s in Set.Iio (distribution f t μ), rearrangement f s μ
      = ∫⁻ x in {y | t < ‖f y‖ₑ}, ‖f x‖ₑ ∂μ := by
  rw [setLIntegral_Iio_rearrangement_eq_lintegral_min,
    setLIntegral_eq_lintegral_measure_inter hf.enorm
      (nullMeasurableSet_lt measurable_const.aemeasurable hf.enorm)]
  congr with s
  rw [← antitone_distribution.map_max, distribution]
  congr 1
  ext x
  aesop

-- Lemma 1.1.24 of [Ian Tice]
/-- The integral of `‖f‖ₑ` over `E` is at most `∫₀^{μ E} f^*`. -/
lemma setLIntegral_enorm_le_setLIntegral_Iio_rearrangement (hf : AEStronglyMeasurable f μ)
    {E : Set α} (hE : NullMeasurableSet E μ) :
    ∫⁻ x in E, ‖f x‖ₑ ∂μ ≤ ∫⁻ s in Set.Iio (μ E), rearrangement f s μ := by
  rw [setLIntegral_Iio_rearrangement_eq_lintegral_min,
    setLIntegral_enorm_eq_lintegral_measure_inter hf hE]
  gcongr with s
  exact le_min (measure_mono Set.inter_subset_right) (measure_mono Set.inter_subset_left)

/-- Lower bound for `∫⁻ x in E, ‖f x‖ₑ ∂μ` if `E` lies between the superlevel sets of `f` at `r`
and at `a ≤ r`. -/
private lemma mul_add_setLIntegral_Ici_distribution_le_setLIntegral_enorm
    (hf : AEStronglyMeasurable f μ) {E : Set α} (hE : NullMeasurableSet E μ) {a r : ℝ≥0∞}
    (har : a ≤ r) (hrE : {y | r < ‖f y‖ₑ} ⊆ E) (hEa : E ⊆ {y | a < ‖f y‖ₑ}) :
    a * μ E + ∫⁻ s in Set.Ici r, distribution f s μ ≤ ∫⁻ x in E, ‖f x‖ₑ ∂μ := by
  rw [setLIntegral_enorm_eq_lintegral_measure_inter hf hE,
    ← lintegral_add_compl (fun s ↦ μ (E ∩ {y | s < ‖f y‖ₑ})) (measurableSet_Iio (a := r)),
    Set.compl_Iio]
  gcongr ?_ + ?_
  · calc a * μ E
        = ∫⁻ s in Set.Iio a, μ E := by rw [setLIntegral_const, ENNReal.volume_Iio, mul_comm]
      _ = ∫⁻ s in Set.Iio a, μ (E ∩ {y | s < ‖f y‖ₑ}) :=
        setLIntegral_congr_fun measurableSet_Iio fun s hs ↦ by
          rw [Set.inter_eq_left.mpr (hEa.trans (antitone_setOf_lt_enorm hs.le))]
      _ ≤ _ := lintegral_mono_set (Set.Iio_subset_Iio har)
  · refine (setLIntegral_congr_fun measurableSet_Ici fun s hs ↦ ?_).le
    rw [Set.inter_eq_right.mpr ((antitone_setOf_lt_enorm hs).trans hrE)]
    rfl

--Theorem 4.17 in https://doi.org/10.1007/978-3-319-30034-4
lemma setLIntegral_Iio_rearrangement_eq_iSup [NoAtoms' μ] (hf : AEStronglyMeasurable f μ) :
    ∫⁻ s in Set.Iio t, rearrangement f s μ
      = ⨆ (E : Set α) (_ : NullMeasurableSet E μ) (_ : μ E ≤ t), ∫⁻ x in E, ‖f x‖ₑ ∂μ := by
  refine le_antisymm ?_ (iSup₂_le fun E hE ↦ iSup_le fun hμE ↦
    (setLIntegral_enorm_le_setLIntegral_Iio_rearrangement hf hE).trans
      (lintegral_mono_set (Set.Iio_subset_Iio hμE)))
  have hr := distribution_rearrangement_le (f := f) (x := t) (μ := μ)
  rw [setLIntegral_Iio_rearrangement_eq_rearrangement_mul_add_setLIntegral_Ici_distribution]
  set r := rearrangement f t μ
  rcases eq_or_ne r 0 with hr0 | hr0
  · -- `E := {y | 0 < ‖f y‖ₑ}`
    have h := mul_add_setLIntegral_Ici_distribution_le_setLIntegral_enorm hf
      (nullMeasurableSet_lt_enorm hf) le_rfl subset_rfl subset_rfl (a := r) (r := r)
    rw [hr0, zero_mul] at h ⊢
    exact le_iSup₂_of_le _ (nullMeasurableSet_lt_enorm hf) (le_iSup_of_le (hr0 ▸ hr) h)
  -- For `a < r`, a set of measure `t` between the superlevel sets at `r` and at `a` gives the
  -- lower bound `a * t + ∫_r^∞ d_f`. Let `a → r`.
  obtain ⟨a, -, ha, ha_lim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.mpr hr0)
  refine le_of_tendsto' ((ENNReal.Tendsto.mul_const ha_lim (.inl hr0)).add_const _) fun n ↦ ?_
  obtain ⟨E, hE, hrE, hEa, hμE⟩ := NoAtoms'.exists_nullmeasurable_between_measure_eq
    (nullMeasurableSet_lt_enorm hf) (nullMeasurableSet_lt_enorm hf)
    (antitone_setOf_lt_enorm (ha n).2.le) hr (lt_rearrangement_iff_lt_distribution.mp (ha n).2).le
  refine le_iSup₂_of_le E hE (le_iSup_of_le hμE.le ?_)
  exact hμE ▸ mul_add_setLIntegral_Ici_distribution_le_setLIntegral_enorm hf hE (ha n).2.le hrE hEa

end ContinuousENorm

section ESeminormedAddMonoid

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] [ContinuousAdd ε] {f g : α → ε}

--Remark 4.18 in https://doi.org/10.1007/978-3-319-30034-4
lemma setLIntegral_Iio_rearrangement_add_le [SigmaFinite μ]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ s in Set.Iio t, rearrangement (f + g) s μ
      ≤ (∫⁻ s in Set.Iio t, rearrangement f s μ) + ∫⁻ s in Set.Iio t, rearrangement g s μ := by
  wlog na : NoAtoms' μ
  · -- Pass to `μ.prod volume` on `unitInterval`, which has no atoms and the same rearrangements.
    let ν := @volume unitInterval
    simp_rw [← rearrangement_comp_fst (ν := ν) (f := f), ← rearrangement_comp_fst (ν := ν) (f := g),
      ← rearrangement_comp_fst (ν := ν) (f := f + g)]
    exact this (μ := μ.prod ν) (f := fun x ↦ f x.1) (g := fun x ↦ g x.1) hf.comp_fst hg.comp_fst
      inferInstance
  rw [setLIntegral_Iio_rearrangement_eq_iSup (hf.add hg)]
  refine iSup₂_le fun E hE ↦ iSup_le fun hμE ↦ ?_
  calc ∫⁻ x in E, ‖(f + g) x‖ₑ ∂μ
      ≤ ∫⁻ x in E, ‖f x‖ₑ + ‖g x‖ₑ ∂μ := lintegral_mono fun _ ↦ enorm_add_le _ _
    _ = (∫⁻ x in E, ‖f x‖ₑ ∂μ) + ∫⁻ x in E, ‖g x‖ₑ ∂μ := lintegral_add_left' (by fun_prop) _
    _ ≤ (∫⁻ s in Set.Iio (μ E), rearrangement f s μ) + ∫⁻ s in Set.Iio (μ E), rearrangement g s μ :=
      add_le_add (setLIntegral_enorm_le_setLIntegral_Iio_rearrangement hf hE)
        (setLIntegral_enorm_le_setLIntegral_Iio_rearrangement hg hE)
    _ ≤ _ := by gcongr

end ESeminormedAddMonoid

end MeasureTheory
