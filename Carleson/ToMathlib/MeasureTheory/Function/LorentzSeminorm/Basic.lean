module

public import Carleson.ToMathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Defs
public import Carleson.ToMathlib.MeasureTheory.Integral.Layercake
public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LpNorm.Misc
public import Carleson.ToMathlib.Topology.ContinuousOn

/- Upstreaming status: still needs some cleanup, and more analogues to mathlib lemmas about eLpNorm
could be added -/

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter

open scoped NNReal ENNReal Topology

variable {α ε ε' : Type*} {m m0 : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α} [ENorm ε]
  [ENorm ε']

namespace MeasureTheory

--Proof analogous to eLpNorm_congr_enorm_ae
theorem eLorentzNorm_congr_enorm_ae [TopologicalSpace ε] [TopologicalSpace ε'] {f : α → ε'}
    {g : α → ε} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ₑ = ‖g x‖ₑ) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ :=
  le_antisymm (eLorentzNorm_mono_enorm_ae hf <| Filter.EventuallyEq.le hfg)
    (eLorentzNorm_mono_enorm_ae hg <| (Filter.EventuallyEq.symm hfg).le)

--Proof analogous to eLpNorm_congr_ae
theorem eLorentzNorm_congr_ae [TopologicalSpace ε'] {f g : α → ε'} (hfg : f =ᵐ[μ] g) :
    eLorentzNorm f p q μ = eLorentzNorm g p q μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_congr_enorm_ae hf (hf.congr hfg) <| hfg.mono fun _x hx => hx ▸ rfl
  · rw [eLorentzNorm_of_not_aestronglyMeasurable hf,
      eLorentzNorm_of_not_aestronglyMeasurable ((aestronglyMeasurable_congr hfg).not.mp hf)]

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
@[simp]
theorem eLorentzNorm_enorm {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ = eLorentzNorm f p q μ :=
  eLorentzNorm_congr_enorm_ae hf.enorm.aestronglyMeasurable hf <|
    Eventually.of_forall fun _ => enorm_enorm _

lemma eLorentzNorm'_eq_zero_of_ae_enorm_zero {f : α → ε}
  (h : enorm ∘ f =ᵐ[μ] 0) (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤) :
    eLorentzNorm' f p q μ = 0 := by
  unfold eLorentzNorm'
  conv in ↑t * distribution f _ μ ^ p⁻¹.toReal =>
    rw [distribution_eq_zero_of_ae_zero_enorm h,
    ENNReal.zero_rpow_of_pos (by simp only [ENNReal.toReal_inv, inv_pos]; apply ENNReal.toReal_pos p_ne_zero p_ne_top),
    mul_zero]
  simp

section

variable {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]

lemma eLorentzNorm_eq_zero_of_ae_enorm_zero {f : α → ε} (hf : AEStronglyMeasurable f μ)
    (h : enorm ∘ f =ᵐ[μ] 0) :
    eLorentzNorm f p q μ = 0 := by
  simp only [eLorentzNorm, hf, ↓reduceIte, ite_eq_left_iff]
  intro p_ne_zero
  rw [show eLpNormEssSup f μ = 0 from ENNReal.essSup_eq_zero_iff.mpr h]
  simp only [mul_zero, ite_self, ite_eq_left_iff]
  intro p_ne_top
  exact eLorentzNorm'_eq_zero_of_ae_enorm_zero h p_ne_zero p_ne_top

lemma eLorentzNorm'_eq_zero_of_ae_zero {f : α → ε}
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤) (h : f =ᵐ[μ] 0) :
    eLorentzNorm' f p q μ = 0 := by
  apply eLorentzNorm'_eq_zero_of_ae_enorm_zero _ p_ne_zero p_ne_top
  filter_upwards [h]
  simp +contextual

lemma eLorentzNorm_eq_zero_of_ae_zero {f : α → ε} (h : f =ᵐ[μ] 0) :
    eLorentzNorm f p q μ = 0 := by
  apply eLorentzNorm_eq_zero_of_ae_enorm_zero (aestronglyMeasurable_zero.congr h.symm)
  filter_upwards [h]
  simp +contextual

@[simp]
lemma eLorentzNorm_zero : eLorentzNorm (0 : α → ε) p q μ = 0 := by
  apply eLorentzNorm_eq_zero_of_ae_enorm_zero aestronglyMeasurable_zero
  simp

@[simp]
lemma eLorentzNorm_zero' : eLorentzNorm (fun _ : α ↦  (0 : ε)) p q μ = 0 := eLorentzNorm_zero

end

section ENormedAddMonoid -- TODO: do all of these results require positive definiteness?

variable {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]

theorem ae_eq_zero_of_eLorentzNorm'_eq_zero {f : α → ε} (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤)
    (q_ne_zero : q ≠ 0) (h : eLorentzNorm' f p q μ = 0) :
    f =ᵐ[μ] 0 := by
  rw [eLorentzNorm', mul_eq_zero, eLpNorm_eq_zero_iff q_ne_zero] at h
  contrapose! h
  constructor
  · simp [p_ne_zero]
  rw [withDensity_ae_eq (by fun_prop) (by simp)]
  simp_rw [← Measure.measure_support_eq_zero_iff]
  simp only [ENNReal.toReal_inv, Function.support_mul, Function.support_ofNNReal]
  rw [Function.support_rpow_of_pos (by rw [inv_pos]; apply ENNReal.toReal_pos p_ne_zero p_ne_top)]
  have : (fun (x : ℝ≥0) ↦ distribution f x μ) = (fun x ↦ distribution f x μ) ∘ ENNReal.ofNNReal := by
    ext x
    simp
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
    (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤) (q_ne_zero : q ≠ 0) :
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

variable {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] in
lemma eLorentzNorm_eq_eLpNorm {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f p p μ = eLpNorm f p μ := by
  by_cases p_zero : p = 0
  · simp [p_zero, hf]
  by_cases p_eq_top : p = ∞
  · simp [p_eq_top, hf]
  have p_eq : p = .ofReal p.toReal := by simp [p_eq_top]
  simp only [eLorentzNorm, eLorentzNorm', hf, p_zero, ↓reduceIte, p_eq_top]
  calc _
    _ = (ENNReal.ofReal p.toReal  * ∫⁻ t in Set.Ioi (0 : ℝ), distribution f (.ofReal t) μ *
      ENNReal.ofReal t ^ (p.toReal - 1) ) ^ p⁻¹.toReal := by
        rw [← p_eq, eLpNorm_eq_eLpNorm' p_zero p_eq_top (by fun_prop), eLpNorm'_eq_lintegral_enorm,
          ENNReal.mul_rpow_of_nonneg, lintegral_withDensity_eq_lintegral_mul_non_measurable]
        · simp only [ENNReal.toReal_inv, enorm_eq_self, one_div]
          congr 2
          simp only [Pi.mul_apply]
          rw [lintegral_nnreal_eq_lintegral_Ioi_ofReal
            (f := fun x ↦ x⁻¹ * (x * distribution f x μ ^ p.toReal⁻¹)^ p.toReal)]
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          simp only
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by simp), ← mul_assoc, ← ENNReal.rpow_neg_one,
              ← ENNReal.rpow_add _ _ (by simpa) (by simp), mul_comm]
          congr 2
          · rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨p_zero, p_eq_top⟩),
              ENNReal.rpow_one]
          · exact neg_add_eq_sub 1 p.toReal
        · exact Measurable.inv measurable_coe_nnreal_ennreal
        · rw[Filter.eventually_iff_exists_mem]
          use {x | x ≠ 0}
          constructor
          · simp [mem_ae_iff]
          · intro x hx
            rw [ENNReal.inv_lt_top, ENNReal.coe_pos]
            exact pos_of_ne_zero hx
        · simp
    _ = (ENNReal.ofReal p.toReal  * ∫⁻ t in Set.Ioi (0 : ℝ), distribution f (.ofReal t) μ *
      ENNReal.ofReal (t ^ (p.toReal - 1)) ) ^ p.toReal⁻¹ := by
        rw [ENNReal.toReal_inv]
        congr 2
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simp [ENNReal.ofReal_rpow_of_pos ht]
    _ = eLpNorm f (.ofReal p.toReal) μ := (eLpNorm_eq_distribution hf (ENNReal.toReal_pos p_zero p_eq_top)).symm
    _ = eLpNorm f p μ := by congr; exact p_eq.symm

variable {ε' : Type*} [TopologicalSpace ε'] [ContinuousENorm ε'] in
lemma MemLorentz_iff_MemLp {f : α → ε'} : MemLorentz f p p μ ↔ MemLp f p μ :=
    ⟨fun h ↦ (eLorentzNorm_eq_eLpNorm h.aestronglyMeasurable).symm.trans_lt h,
    fun h ↦ (eLorentzNorm_eq_eLpNorm h.aestronglyMeasurable).trans_lt h⟩

end MeasureTheory
