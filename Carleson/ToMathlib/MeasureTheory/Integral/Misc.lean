module

public import Carleson.ToMathlib.MeasureTheory.Function.SimpleFunc
public import Carleson.ToMathlib.MeasureTheory.Measure.AEMeasurable
public import Carleson.ToMathlib.MeasureTheory.Measure.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

--Upstreaming status: not sure if this should go to mathlib; proof might be shortened

public section

open NNReal ENNReal MeasureTheory

-- This is Theorem 4.19 in https://doi.org/10.1007/978-3-319-30034-4
theorem lintegral_antitone_mul_le {f g k : ℝ≥0 → ℝ≥0∞} (hf : AEMeasurable f) (hg : AEMeasurable g)
  (h : ∀ {t}, ∫⁻ s in Set.Iio t, f s ≤ ∫⁻ s in Set.Iio t, g s) (hk : Antitone k) :
    ∫⁻ s, k s * f s ≤ ∫⁻ s, k s * g s := by
  revert k
  apply Antitone.ennreal_induction'
  · apply SimpleFunc.antitone_induction
    · intro c b
      simp_rw [SimpleFunc.restrict_apply _ measurableSet_Iio, ← Set.indicator_mul_left]
      simp only [SimpleFunc.coe_const, Function.const_apply, measurableSet_Iio, lintegral_indicator]
      rw [lintegral_const_mul'' _ hf.restrict, lintegral_const_mul'' _ hg.restrict]
      gcongr 1
      exact h
    · intro c b
      simp_rw [SimpleFunc.restrict_apply _ measurableSet_Iic, ← Set.indicator_mul_left]
      simp only [SimpleFunc.coe_const, Function.const_apply, measurableSet_Iic, lintegral_indicator]
      rw [lintegral_const_mul'' _ hf.restrict, lintegral_const_mul'' _ hg.restrict]
      gcongr 1
      convert! (@h b) using 2
      · exact Measure.restrict_congr_set Iio_ae_eq_Iic.symm
      · exact Measure.restrict_congr_set Iio_ae_eq_Iic.symm
    · intro c
      simp only [SimpleFunc.coe_const, Function.const_apply]
      rw [lintegral_const_mul'' _ hf, lintegral_const_mul'' _ hg]
      gcongr 1
      have hf' : f = ⨆ (i : ℕ), (Set.Iic (i : ℝ≥0)).indicator f := by
        rw [Set.iSup_indicator bot_eq_zero monotone_const, iSup_const]
        · convert (Set.indicator_univ f).symm
          apply iUnion_Iic_of_not_bddAbove_range
          rw [not_bddAbove_iff]
          intro x
          use (Nat.ceil (x.toReal + 1))
          simp only [Set.mem_range, Nat.cast_inj, exists_eq, true_and]
          apply (Nat.le_ceil (x + 1)).trans_lt'
          simp
        intro n m hnm
        simpa
      have hg' : g = ⨆ (i : ℕ), (Set.Iic (i : ℝ≥0)).indicator g := by
        rw [Set.iSup_indicator bot_eq_zero monotone_const, iSup_const]
        · convert (Set.indicator_univ g).symm
          apply iUnion_Iic_of_not_bddAbove_range
          rw [not_bddAbove_iff]
          intro x
          use (Nat.ceil (x.toReal + 1))
          simp only [Set.mem_range, Nat.cast_inj, exists_eq, true_and]
          apply (Nat.le_ceil (x + 1)).trans_lt'
          simp
        intro n m hnm
        simpa
      rw [hf', hg']
      simp only [iSup_apply, ge_iff_le]
      rw [lintegral_iSup', lintegral_iSup']
      · gcongr 1 with n
        simp only [measurableSet_Iic, lintegral_indicator]
        convert! (@h n) using 2
        · exact Measure.restrict_congr_set Iio_ae_eq_Iic.symm
        · exact Measure.restrict_congr_set Iio_ae_eq_Iic.symm
      · intro n
        apply AEMeasurable.indicator hg measurableSet_Iic
      · filter_upwards []
        intro x n m hmn
        simp only
        gcongr
      · intro n
        apply AEMeasurable.indicator hf measurableSet_Iic
      · filter_upwards []
        intro x n m hmn
        simp only
        gcongr
    · intro k c t measurable_t hks hk ht
      simp only [FunLike.coe_add, Pi.add_apply]
      simp_rw [add_mul]
      rw [lintegral_add_left' (f := fun s => k s * f s) ((SimpleFunc.aemeasurable _).mul hf),
          lintegral_add_left' (f := fun s => k s * g s) ((SimpleFunc.aemeasurable _).mul hg)]
      gcongr
  · intro fs monotone_fs hfs
    simp only
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup', lintegral_iSup']
    · gcongr 1 with n
      exact hfs n
    · fun_prop
    · filter_upwards []
      intro x
      apply Monotone.mul_const _ (by simp)
      intro n m hmn
      apply monotone_fs hmn
    · fun_prop
    · filter_upwards []
      intro x
      apply Monotone.mul_const _ (by simp)
      intro n m hmn
      apply monotone_fs hmn

namespace MeasureTheory

/-- If `d ≤ 1` has finite integral `T`, then the mass of `d` above `T` equals the missing mass
`∫⁻ t in Iio T, 1 - d t` below `T`. -/
lemma setLIntegral_Ici_lintegral_eq_setLIntegral_Iio_one_sub {d : ℝ≥0∞ → ℝ≥0∞} (hd : d ≤ 1)
    (hd' : AEMeasurable d) (hT : ∫⁻ t, d t ≠ ∞) :
    ∫⁻ t in Set.Ici (∫⁻ t, d t), d t = ∫⁻ t in Set.Iio (∫⁻ t, d t), (1 - d t) := by
  set T := ∫⁻ t, d t
  have hsplit : (∫⁻ t in Set.Iio T, d t) + ∫⁻ t in Set.Ici T, d t = T := by
    rw [← Set.compl_Iio, lintegral_add_compl _ measurableSet_Iio]
  have hfin : ∫⁻ t in Set.Iio T, d t ≠ ∞ :=
    ne_top_of_le_ne_top hT (setLIntegral_le_lintegral _ _)
  rw [lintegral_sub' (f := fun _ ↦ 1) hd'.restrict hfin (ae_of_all _ hd), setLIntegral_const,
    one_mul,
    ENNReal.volume_Iio]
  exact ENNReal.eq_sub_of_add_eq hfin ((add_comm _ _).trans hsplit)

/-- A bathtub-type inequality: for antitone `f` and a density `d ≤ 1`, integrating `f` against
`d` gives at most the integral of `f` over `[0, ∫⁻ d)`. -/
lemma _root_.Antitone.lintegral_withDensity_le {f d : ℝ≥0∞ → ℝ≥0∞} (hf : Antitone f)
    (hf' : AEMeasurable f) (hd : d ≤ 1) (hd' : AEMeasurable d) :
    ∫⁻ t, f t ∂volume.withDensity d ≤ ∫⁻ t in Set.Iio (∫⁻ t, d t), f t := by
  set T := ∫⁻ t, d t with hT_def
  rcases eq_or_ne T ∞ with hT | hT
  · have : Set.Iio (∞ : ℝ≥0∞) =ᵐ[volume] Set.univ :=
      ae_eq_univ.mpr (by simp [Set.compl_Iio])
    rw [hT, Measure.restrict_congr_set this, Measure.restrict_univ]
    refine lintegral_mono' ?_ le_rfl
    calc volume.withDensity d ≤ volume.withDensity 1 := withDensity_mono (ae_of_all _ hd)
      _ = volume := withDensity_one
  have h_upper : ∫⁻ t in Set.Ici T, d t * f t ≤ ∫⁻ t in Set.Iio T, (1 - d t) * f t :=
    calc ∫⁻ t in Set.Ici T, d t * f t
        ≤ ∫⁻ t in Set.Ici T, d t * f T :=
          setLIntegral_mono' measurableSet_Ici fun t ht ↦ by gcongr; exact hf ht
      _ = (∫⁻ t in Set.Iio T, (1 - d t)) * f T := by
          rw [lintegral_mul_const'' _ hd'.restrict, hT_def,
            setLIntegral_Ici_lintegral_eq_setLIntegral_Iio_one_sub hd hd' (hT_def ▸ hT)]
      _ = ∫⁻ t in Set.Iio T, (1 - d t) * f T := (lintegral_mul_const'' _ (by fun_prop)).symm
      _ ≤ ∫⁻ t in Set.Iio T, (1 - d t) * f t :=
          setLIntegral_mono' measurableSet_Iio fun t ht ↦ by gcongr; exact hf ht.le
  rw [← lintegral_add_compl _ (measurableSet_Iio (a := T)), Set.compl_Iio,
    setLIntegral_withDensity_eq_lintegral_mul₀' hd' (by fun_prop) measurableSet_Iio,
    setLIntegral_withDensity_eq_lintegral_mul₀' hd' (by fun_prop) measurableSet_Ici]
  simp only [Pi.mul_apply]
  calc (∫⁻ t in Set.Iio T, d t * f t) + ∫⁻ t in Set.Ici T, d t * f t
      ≤ (∫⁻ t in Set.Iio T, d t * f t) + ∫⁻ t in Set.Iio T, (1 - d t) * f t := by gcongr
    _ = ∫⁻ t in Set.Iio T, f t := by
      rw [← lintegral_add_left' (f := fun t ↦ d t * f t) (hd'.mul hf').restrict]
      refine setLIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
      have : d t ≤ 1 := hd t
      rw [← add_mul, add_tsub_cancel_of_le this, one_mul]

end MeasureTheory
