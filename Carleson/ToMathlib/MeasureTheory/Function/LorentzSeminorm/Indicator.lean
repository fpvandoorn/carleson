module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Basic

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal Topology

variable {α ε ε' : Type*} {m m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α} [ENorm ε]
  [ENorm ε']

namespace MeasureTheory

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

lemma eLorentzNorm'_indicator_const' {a : ε} {s : Set α} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤)
    (q_ne_zero : q ≠ 0) (q_ne_top : q ≠ ⊤) :
    eLorentzNorm' (s.indicator (Function.const α a)) p q μ
      = (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ * ‖a‖ₑ := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos p_ne_zero p_ne_top
  have hq : 0 < q.toReal := ENNReal.toReal_pos q_ne_zero q_ne_top
  set S : Set ℝ≥0 := ENNReal.ofNNReal ⁻¹' Set.Iio ‖a‖ₑ
  have hS : MeasurableSet S := measurable_coe_nnreal_ennreal measurableSet_Iio
  have h_eq : (fun t : ℝ≥0 ↦
      (t : ℝ≥0∞) * distribution (s.indicator (Function.const α a)) t μ ^ p⁻¹.toReal)
      = μ s ^ p.toReal⁻¹ • S.indicator (fun t ↦ (t : ℝ≥0∞)) := by
    ext t
    by_cases ht : (t : ℝ≥0∞) < ‖a‖ₑ
    · simp [← Function.const_def, distribution_indicator_const, ht, S, mul_comm]
    · simp [← Function.const_def, distribution_indicator_const, ht, S, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)]
  have h_int : ∫⁻ t : ℝ≥0, S.indicator (fun t ↦ (t : ℝ≥0∞)) t ^ q.toReal
      ∂(volume.withDensity (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹)) = ‖a‖ₑ ^ q.toReal / q := by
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
      _ = ∫⁻ t in Set.Iio ‖a‖ₑ, t ^ (q.toReal - 1) :=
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
  simp only [div_eq_mul_inv]
  ring

lemma eLorentzNorm'_indicator_const {a : ε} (ha : ‖a‖ₑ ≠ ⊤)
  {s : Set α} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤) :
    eLorentzNorm' (s.indicator (Function.const α a)) p 1 μ = p * (‖a‖ₑ * μ s ^ p⁻¹.toReal) := by
  rw [eLorentzNorm'_eq_integral_distribution_rpow]
  congr
  simp_rw [← Function.const_def, distribution_indicator_const (ε := ε) (μ := μ) (s := s) (a := a)]
  unfold Set.indicator
  simp only [ENNReal.toReal_inv, ite_pow]
  symm
  calc ‖a‖ₑ * μ s ^ p.toReal⁻¹
    _ = (∫⁻ (t : ℝ≥0), (Set.Iio ‖a‖ₑ.toNNReal).indicator (fun x ↦ μ s ^ p.toReal⁻¹) t) := by
      rw [lintegral_indicator_const measurableSet_Iio, mul_comm]
      congr 1
      rw [NNReal.volume_Iio, ENNReal.coe_toNNReal ha]
  congr with t
  unfold Set.indicator
  rw [ENNReal.zero_rpow_of_pos (by simp only [inv_pos]; exact ENNReal.toReal_pos p_ne_zero p_ne_top)]
  congr 1
  simp only [Set.mem_Iio, eq_iff_iff]
  exact (ENNReal.coe_lt_iff_lt_toNNReal ha).symm

lemma eLorentzNorm_indicator_const₀ {a : ε} {s : Set α} (hs : NullMeasurableSet s μ) :
  eLorentzNorm (s.indicator (Function.const α a)) p q μ
    = if p = 0 then 0
      else if q = 0 then 0
      else if p = ∞ then
        (if μ s = 0 then 0 else if q = ∞ then ‖a‖ₑ else ∞ * ‖a‖ₑ)
      else if q = ∞ then
        μ s ^ p.toReal⁻¹ * ‖a‖ₑ
      else
        (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ * ‖a‖ₑ := by
  have hf : AEStronglyMeasurable (s.indicator (Function.const α a)) μ :=
    aestronglyMeasurable_const.indicator₀ hs
  rw [eLorentzNorm, ite_eq_left hf]
  split_ifs with h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals try rfl
  · exact eLpNormEssSup_indicator_const_eq' h₄
  · unfold Function.const
    rw [eLpNormEssSup_indicator_const_eq s a h₄]
  · unfold Function.const
    rw [eLpNormEssSup_indicator_const_eq' h₅]
    exact CommMonoidWithZero.mul_zero ⊤
  · congr
    exact eLpNormEssSup_indicator_const_eq s a h₅
  · simp [h₆]
  · have hp : 0 < p.toReal⁻¹ := by positivity [ENNReal.toReal_pos h₀ h₁]
    rw [h₇, eLorentzNorm'_exponent_top, mul_comm]
    calc _
      _ = ⨆ (t : ℝ≥0) (_ : (t : ℝ≥0∞) < ‖a‖ₑ), t * μ s ^ p.toReal⁻¹ := by
        refine iSup_congr fun t ↦ ?_
        by_cases ht : (t : ℝ≥0∞) < ‖a‖ₑ <;> simp [← Function.const_def, distribution_indicator_const, ht, hp]
      _ = ‖a‖ₑ * μ s ^ p.toReal⁻¹ := by
        simp_rw [← ENNReal.iSup_mul]
        congr
        exact le_antisymm (iSup₂_le fun t ht ↦ ht.le)
          (ENNReal.le_of_forall_nnreal_lt fun r hr ↦ le_iSup₂_of_le r hr le_rfl)
  · exact eLorentzNorm'_indicator_const' h₀ h₁ h₆ h₇

lemma eLorentzNorm_indicator_const {a : ε} {s : Set α} (hs : MeasurableSet s) :
  eLorentzNorm (s.indicator (Function.const α a)) p q μ
    = if p = 0 then 0
      else if q = 0 then 0
      else if p = ∞ then
        (if μ s = 0 then 0 else if q = ∞ then ‖a‖ₑ else ∞ * ‖a‖ₑ)
      else if q = ∞ then
        μ s ^ p.toReal⁻¹ * ‖a‖ₑ
      else
        (p / q) ^ q.toReal⁻¹ * μ s ^ p.toReal⁻¹ * ‖a‖ₑ :=
    eLorentzNorm_indicator_const₀ hs.nullMeasurableSet

end MeasureTheory
