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

lemma _root_.Antitone.lintegral_withDensity_le {f d : ℝ≥0∞ → ℝ≥0∞} (hf : Antitone f)
  (hf' : AEMeasurable f) (hd : d ≤ 1) (hd' : AEMeasurable d) :
    ∫⁻ t, f t ∂volume.withDensity d ≤ ∫⁻ t in Set.Iio (∫⁻ t, d t), f t := by
  set T := ∫⁻ t, d t with T_def
  by_cases d_int : T = ⊤
  · rw [d_int, lintegral_withDensity_eq_lintegral_mul₀' hd' (by fun_prop)]
    simp only [Pi.mul_apply]
    calc _
      _ = ∫⁻ t in Set.univ, d t * f t := by simp
      _ = (∫⁻ t in Set.Iio ⊤, d t * f t) + ∫⁻ t in {⊤}, d t * f t := by
        rw [← lintegral_union (measurableSet_singleton _) (by simp)]
        simp
      _ ≤ ∫⁻ (t : ℝ≥0∞) in Set.Iio ⊤, f t := by
        simp only [Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure,
          add_zero]
        apply setLIntegral_mono' measurableSet_Iio
        intro x _
        nth_rw 2 [← one_mul (f x)]
        gcongr
        exact hd x
  have d_int' : ∫⁻ (s : ℝ≥0∞) in Set.Iio T, d s ≠ ⊤ := by
    rw [← ne_eq] at d_int
    rw [← lt_top_iff_ne_top] at *
    apply d_int.trans_le'
    nth_rw 2 [T_def]
    apply setLIntegral_le_lintegral
  by_cases f_int : ∫⁻ (s : ℝ≥0∞) in Set.Iio T, f s = ⊤
  · rw [f_int]
    simp
  have f_int' : ∫⁻ (s : ℝ≥0∞) in Set.Iio T, (1 - d s) * f s ≠ ⊤ := by
    rw [← ne_eq] at f_int
    rw [← lt_top_iff_ne_top] at *
    apply f_int.trans_le'
    apply setLIntegral_mono' measurableSet_Iio
    intro x hx
    nth_rw 2 [← one_mul (f x)]
    gcongr
    simp
  calc _
    _ = ∫⁻ t in Set.Iio T, f t ∂volume.withDensity d + ∫⁻ t in Set.Ici T, f t ∂volume.withDensity d := by
      rw [← lintegral_union measurableSet_Ici (Set.Iio_disjoint_Ici le_rfl)]
      simp
    _ = ((∫⁻ t in Set.Iio T, f t) - ∫⁻ t in Set.Iio T, (1 - d t) * f t)
        + ∫⁻ t in Set.Ici T, f t ∂volume.withDensity d := by
      congr 1
      rw [setLIntegral_withDensity_eq_lintegral_mul₀' hd' (by fun_prop) measurableSet_Iio]
      simp only [Pi.mul_apply]
      calc _
        _ = ∫⁻ t in Set.Iio T, (1 - (1 - d t)) * f t := by
          congr with s
          congr
          symm
          apply ENNReal.sub_sub_cancel ENNReal.one_ne_top (hd s)
        _ = (∫⁻ t in Set.Iio T, f t) - ∫⁻ t in Set.Iio T, (1 - d t) * f t := by
          rw [← lintegral_sub' (by fun_prop) f_int']
          · apply setLIntegral_congr_fun_ae measurableSet_Iio
            have : ∀ᵐ (s : ℝ≥0∞), s ≠ 0 := Measure.ae_ne volume 0
            filter_upwards [this] with t t_ne_zero ht
            rw [ENNReal.sub_mul, one_mul]
            intros
            contrapose f_int
            rw [eq_top_iff]
            calc ⊤
              _ = ∫⁻ (s : ℝ≥0∞) in Set.Iio t, ⊤ := by
                simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
                  Set.univ_inter]
                rw [ENNReal.volume_Iio, ENNReal.top_mul t_ne_zero]
              _ = ∫⁻ (s : ℝ≥0∞) in Set.Iio t, f s := by
                apply setLIntegral_congr_fun measurableSet_Iio
                intro s hs
                simp only
                symm
                rw [eq_top_iff, ← f_int]
                apply hf hs.le
              _ ≤ ∫⁻ (s : ℝ≥0∞) in Set.Iio T, f s := by
                gcongr
                exact ht.le
          · filter_upwards []
            intro s
            nth_rw 2 [← one_mul (f s)]
            apply mul_le_mul_left
            simp
    _ ≤ (∫⁻ t in Set.Iio T, f t)
        + ((∫⁻ t in Set.Ici T, f t ∂volume.withDensity d)
            - ∫⁻ t in Set.Iio T, (1 - d t) * f t) := by
      rw [ENNReal.sub_add_eq_add_sub _ f_int']
      · apply add_tsub_le_assoc
      · apply setLIntegral_mono' measurableSet_Iio
        intro x hx
        nth_rw 2 [← one_mul (f x)]
        gcongr
        simp
    _ ≤ (∫⁻ t in Set.Iio T, f t)
        + ((∫⁻ t in Set.Ici T, f T ∂volume.withDensity d)
            - ∫⁻ t in Set.Iio T, (1 - d t) * f T) := by
      gcongr 2
      · apply setLIntegral_mono' measurableSet_Ici
        intro s hs
        exact hf hs
      · apply setLIntegral_mono' measurableSet_Iio
        intro s hs
        gcongr
        exact hf hs.le
    _ = (∫⁻ t in Set.Iio T, f t)
        + ((∫⁻ t in Set.Ici T, 1 ∂volume.withDensity d) * f T
            - ((∫⁻ t in Set.Iio T, 1) - ∫⁻ t in Set.Iio T, d t) * f T) := by
      congr 2
      · rw [← lintegral_mul_const'' _ (by fun_prop), one_mul]
      · rw [lintegral_mul_const'' _ (by fun_prop), lintegral_sub' (by fun_prop) d_int']
        filter_upwards []
        exact hd
    _ = (∫⁻ t in Set.Iio T, f t)
        + ((∫⁻ t in Set.Ici T, d t) * f T
            - (∫⁻ t in Set.Ici T, d t) * f T) := by
      congr 2
      · rw [setLIntegral_withDensity_eq_lintegral_mul₀' hd' (by fun_prop) measurableSet_Ici]
        simp
      · congr
        rw [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            ENNReal.volume_Iio]
        nth_rw 1 [T_def]
        have : ∫⁻ t, d t = (∫⁻ t in Set.Iio T, d t) + ∫⁻ t in Set.Ici T, d t := by
          rw [← lintegral_union measurableSet_Ici] <;> simp
        rw [this, ENNReal.add_sub_cancel_left d_int']
    _ = ∫⁻ t in Set.Iio T, f t := by
      simp

end MeasureTheory
