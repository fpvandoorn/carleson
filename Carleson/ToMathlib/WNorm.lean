module

public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Carleson.ToMathlib.Order.ConditionallyCompleteLattice.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Monotonicity
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Rearrangement

@[expose] public section

/-!
# Weak `L^p` norm

The weak `L^p` (quasi)norm `wnorm f p μ`, defined as the Lorentz norm `eLorentzNorm f p ∞ μ`, the
its explicit formula `wnorm_eq_iSup_mul_distribution_rpow`, and the predicate `MemWLp`.
-/

-- Upstreaming status: all of this should go into mathlib, eventually.
-- Most lemmas have the right form, but proofs can often be golfed.
-- Some enorm lemmas require some mathlib refactoring first, so they can be unified with their
-- analogue in current mathlib. Such refactorings include (1) adding a Weak(Pseudo)EMetricSpace
-- class, (2) generalising all lemmas about enorms and • to this setting.

noncomputable section

open NNReal ENNReal NormedSpace MeasureTheory Set Filter Topology Function

namespace MeasureTheory

variable {α α' ε ε₁ ε₂ ε₃ 𝕜 E E₁ E₂ E₃ : Type*} {m : MeasurableSpace α} {m : MeasurableSpace α'}
  {p p' q : ℝ≥0∞} {c : ℝ≥0∞}
  {μ : Measure α} {ν : Measure α'} [NontriviallyNormedField 𝕜]
  {t s x y : ℝ≥0∞} {T : (α → ε₁) → (α' → ε₂)}

section ENorm

variable [ENorm ε] {f g g₁ g₂ : α → ε}

/- Proofs for this file can be found in
Folland, Real Analysis. Modern Techniques and Their Applications, section 6.3. -/

section TopologicalSpace

variable [TopologicalSpace ε]

/-- The weak L^p norm of a function, defined as the Lorentz norm with second exponent `∞`. -/
def wnorm (f : α → ε) (p : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  eLorentzNorm f p ∞ μ

lemma wnorm_of_not_aestronglyMeasurable (hf : ¬ AEStronglyMeasurable f μ) : wnorm f p μ = ∞ :=
  eLorentzNorm_of_not_aestronglyMeasurable hf

@[simp]
lemma wnorm_zero (hf : AEStronglyMeasurable f μ) : wnorm f 0 μ = 0 :=
  eLorentzNorm_exponent_zero hf

@[simp]
lemma wnorm_top (hf : AEStronglyMeasurable f μ) : wnorm f ⊤ μ = eLpNormEssSup f μ :=
  eLorentzNorm_exponent_top_top hf

lemma wnorm_eq_iSup_mul_distribution_rpow (hf : AEStronglyMeasurable f μ) (h₀ : p ≠ 0)
    (h : p ≠ ⊤) :
    wnorm f p μ = ⨆ t : ℝ≥0, t * distribution f t μ ^ p.toReal⁻¹ := by
  rw [wnorm, eLorentzNorm_eq_eLorentzNorm' h₀ h hf, eLorentzNorm'_exponent_top]

lemma wnorm_one (hf : AEStronglyMeasurable f μ) :
    wnorm f 1 μ = ⨆ t : ℝ≥0, t * distribution f t μ := by
  simp [wnorm_eq_iSup_mul_distribution_rpow hf one_ne_zero one_ne_top]

lemma wnorm_toReal_le {f : α → ℝ≥0∞} {p : ℝ≥0∞} :
    wnorm (ENNReal.toReal ∘ f) p μ ≤ wnorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_mono_enorm_ae hf.ennreal_toReal <| .of_forall fun x ↦ by
      simpa [Real.eNorm_eq_ofReal_abs] using ofReal_toReal_le
  · simp [wnorm_of_not_aestronglyMeasurable hf]

lemma wnorm_toReal_eq {f : α → ℝ≥0∞} {p : ℝ≥0∞} (hf : ∀ᵐ x ∂μ, f x ≠ ∞) :
    wnorm (ENNReal.toReal ∘ f) p μ = wnorm f p μ := by
  have hfin : NullMeasurableSet (f ⁻¹' {∞}) μ :=
    .of_null <| measure_eq_zero_iff_ae_notMem.mpr <| by simpa using hf
  by_cases hm : AEStronglyMeasurable f μ; swap
  · rw [wnorm_of_not_aestronglyMeasurable hm, wnorm_of_not_aestronglyMeasurable
      (by rwa [aestronglyMeasurable_ennreal_toReal_iff hfin])]
  refine eLorentzNorm_congr_enorm_ae hm.ennreal_toReal hm ?_
  filter_upwards [hf] with x hx
  simp [Real.eNorm_eq_ofReal_abs, ofReal_toReal hx]

theorem wnorm_eq_iSup_rpow_mul_rearrangement {p : ℝ≥0∞} (p_nonzero : p ≠ 0) (p_ne_top : p ≠ ⊤)
  {f : α → ε} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    wnorm f p μ = ⨆ t : ℝ≥0, t ^ p.toReal⁻¹ * rearrangement f t μ := by
  rw [wnorm_eq_iSup_mul_distribution_rpow hf p_nonzero p_ne_top]
  exact iSup_mul_distribution_rpow_eq_iSup_rpow_mul_rearrangement
    (ENNReal.toReal_pos p_nonzero p_ne_top)

lemma eLorentzNorm_eq_wnorm {f : α → ε} {μ : Measure α} :
    eLorentzNorm f p ∞ μ = wnorm f p μ := rfl

end TopologicalSpace

lemma wnorm_mono_enorm_ae [TopologicalSpace ε] {ε' : Type*} [TopologicalSpace ε'] [ENorm ε']
  {f : α → ε} {g : α → ε'} (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ (x : α) ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    wnorm f p μ ≤ wnorm g p μ :=
  eLorentzNorm_mono_enorm_ae hf h

theorem wnorm_indicator_const {ε} [TopologicalSpace ε] [ESeminormedAddMonoid ε] {a : ε}
    {s : Set α} (hs : MeasurableSet s) (h₀ : p ≠ 0) (h₁ : p ≠ ⊤) :
    wnorm (s.indicator (Function.const α a)) p μ = μ s ^ p.toReal⁻¹ * ‖a‖ₑ := by
  simp [← eLorentzNorm_eq_wnorm, eLorentzNorm_indicator_const hs, h₀, h₁]

lemma wnorm_iSup_of_monotone {α : Type*} [MeasurableSpace α] {p : ℝ≥0∞} (hp : p ≠ 0)
    (f : ℕ → α → ℝ≥0∞) (hf : Monotone f) (μ : Measure α) (hf' : ∀ n, AEMeasurable (f n) μ) :
    wnorm (fun x => ⨆ n, f n x) p μ = ⨆ n, wnorm (f n) p μ := by
  have hm n := (hf' n).aestronglyMeasurable
  have hm' := (AEMeasurable.iSup hf').aestronglyMeasurable
  by_cases hp' : p = ⊤
  · simp_rw [hp', wnorm_top hm', wnorm_top (hm _)]
    apply eLpNormEssSup_iSup
  · simp_rw [wnorm_eq_iSup_mul_distribution_rpow hm' hp hp',
      wnorm_eq_iSup_mul_distribution_rpow (hm _) hp hp']
    unfold distribution
    rw [iSup_comm]; congr with t
    rw [←ENNReal.mul_iSup]; congr
    rw [←(iSup_rpow (toReal_pos hp hp' |> inv_pos_of_pos))]; congr
    simp only [eNorm_eq_self]
    rw [←Monotone.measure_iUnion, iUnion_ofPred]
    · congr with x
      exact lt_iSup_iff
    · apply monotone_ofPred
      intro x
      exact monotone_lt.comp (hf.apply₂ x)

/-- A function is in weak-L^p if it has finite weak L^p norm.
  This implies that it is (strongly a.e.)-measurable, see `MemWLp.aeStronglyMeasurable`. -/
@[fun_prop]
def MemWLp [TopologicalSpace ε] (f : α → ε) (p : ℝ≥0∞) (μ : Measure α) : Prop :=
  wnorm f p μ < ∞

lemma memWLp_iff_memLorentz [TopologicalSpace ε] : MemWLp f p μ ↔ MemLorentz f p ∞ μ := Iff.rfl

@[fun_prop]
lemma MemWLp.aeStronglyMeasurable [TopologicalSpace ε] (hf : MemWLp f p μ) :
    AEStronglyMeasurable f μ :=
  MemLorentz.aestronglyMeasurable hf

lemma MemWLp.wnorm_lt_top [TopologicalSpace ε] (hf : MemWLp f p μ) : wnorm f p μ < ⊤ := hf

lemma MemWLp.ennreal_toReal {f : α → ℝ≥0∞} (hf : MemWLp f p μ) :
    MemWLp (ENNReal.toReal ∘ f) p μ :=
  wnorm_toReal_le.trans_lt hf

/-- If a function `f` is `MemWLp` for `p ≠ 0`, then its norm is almost everywhere finite.
For `p = 0`, the weak norm is always zero, so `hf` is vacuous. -/
-- XXX: is this a good finiteness rule, given that `p` might be hard to infer?
@[aesop (rule_sets := [finiteness]) unsafe apply]
theorem MemWLp.ae_ne_top [TopologicalSpace ε] (hf : MemWLp f p μ) (hp_zero : p ≠ 0 := by positivity) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≠ ∞ := by
  have hm := hf.aeStronglyMeasurable
  by_cases hp_inf : p = ∞
  · rw [hp_inf, MemWLp, wnorm_top hm] at hf
    simp_rw [← lt_top_iff_ne_top]
    exact ae_lt_of_essSup_lt hf
  set A := {x | ‖f x‖ₑ = ∞} with hA
  replace hf := wnorm_eq_iSup_mul_distribution_rpow hm hp_zero hp_inf ▸ hf.wnorm_lt_top
  rw [Filter.eventually_iff, mem_ae_iff]
  simp only [ne_eq, compl_def, mem_ofPred_eq, Decidable.not_not, ← hA]
  have hp_toReal_zero := toReal_ne_zero.mpr ⟨hp_zero, hp_inf⟩
  have h1 (t : ℝ≥0) : μ A ≤ distribution f t μ := by
    refine μ.mono ?_
    simp_all only [ofPred_subset_ofPred, coe_lt_top, implies_true, A]
  set C := ⨆ t : ℝ≥0, t * distribution f t μ ^ p.toReal⁻¹
  by_cases hC_zero : C = 0
  · simp only [ENNReal.iSup_eq_zero, mul_eq_zero, ENNReal.rpow_eq_zero_iff, inv_neg'', C] at hC_zero
    specialize hC_zero 1
    simp only [one_ne_zero, ENNReal.coe_one, toReal_nonneg.not_gt, and_false, or_false,
      false_or] at hC_zero
    exact measure_mono_null (ofPred_subset_ofPred.mpr fun x hx => hx ▸ one_lt_top) hC_zero.1
  by_contra h
  have h2 (t : ℝ≥0) : distribution f t μ ≤ (C / t) ^ p.toReal := by
    rw [← rpow_inv_rpow hp_toReal_zero (distribution ..)]
    refine rpow_le_rpow ?_ toReal_nonneg
    rw [ENNReal.le_div_iff_mul_le (Or.inr hC_zero) (Or.inl coe_ne_top), mul_comm]
    exact le_iSup_iff.mpr fun _ a ↦ a t
  have h3 (t : ℝ≥0) : μ A ≤ (C / t) ^ p.toReal := (h1 t).trans (h2 t)
  have h4 : μ A ≤ μ A / 2 := by
    convert h3 (C * (2 / μ A) ^ p.toReal⁻¹).toNNReal
    rw [coe_toNNReal (by finiteness)]
    nth_rw 1 [← mul_one C]
    rw [ENNReal.mul_div_mul_left _ _ hC_zero hf.ne_top, div_rpow_of_nonneg _ _ toReal_nonneg,
      ENNReal.rpow_inv_rpow hp_toReal_zero, ENNReal.one_rpow, one_div,
        ENNReal.inv_div (Or.inr ofNat_ne_top) (Or.inr (NeZero.ne' 2).symm)]
  have h5 : μ A = 0 := by
    convert (fun hh ↦ ENNReal.half_lt_self hh (ne_top_of_le_ne_top
      (rpow_ne_top_of_nonneg toReal_nonneg ((div_one C).symm ▸ hf.ne_top))
      (h3 1))).mt h4.not_gt
    tauto
  exact h h5

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

lemma iSup_mul_distribution_rpow_le_eLpNorm' (hf : AEStronglyMeasurable f μ) {p : ℝ} (p0 : 0 < p) :
    ⨆ t : ℝ≥0, t * distribution f t μ ^ p⁻¹ ≤ eLpNorm' f p μ := by
  refine iSup_le (fun t ↦ ?_)
  simp_rw [distribution, eLpNorm']
  have p0' : 0 ≤ 1 / p := (div_pos one_pos p0).le
  have set_eq : {x | ofNNReal t < ‖f x‖ₑ} = {x | ofNNReal t ^ p < ‖f x‖ₑ ^ p} := by
    simp [ENNReal.rpow_lt_rpow_iff p0]
  have : ofNNReal t = (ofNNReal t ^ p) ^ (1 / p) := by simp [p0.ne']
  nth_rewrite 1 [inv_eq_one_div p, this, ← mul_rpow_of_nonneg _ _ p0', set_eq]
  refine rpow_le_rpow ?_ p0'
  refine le_trans ?_ <| mul_meas_ge_le_lintegral₀ (hf.eNorm.pow_const p) (ofNNReal t ^ p)
  gcongr
  exact fun x ↦ le_of_lt x

lemma wnorm_le_eLpNorm {p : ℝ≥0∞} (hp : 0 < p) :
    wnorm f p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]
  by_cases h : p = ⊤
  · simp [h, wnorm_top hf, eLpNorm_exponent_top hf]
  · rw [wnorm_eq_iSup_mul_distribution_rpow hf hp.ne' h, eLpNorm_eq_eLpNorm' hp.ne' h hf]
    exact iSup_mul_distribution_rpow_le_eLpNorm' hf (toReal_pos hp.ne' h)

lemma MemLp.memWLp (hp : 0 < p) (hf : MemLp f p μ) : MemWLp f p μ :=
  memWLp_iff_memLorentz.mpr (MemLorentz_of_MemLorentz_ge hp le_top ((MemLorentz_iff_MemLp hp.ne').mpr hf))

lemma wnorm_eq_zero_iff {f : α → ε} (hf : AEStronglyMeasurable f μ) (hp : p ≠ 0) :
    wnorm f p μ = 0 ↔ (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] 0 := by
  rw [← eLorentzNorm_eq_wnorm, ← eLorentzNorm_enorm hf, eLorentzNorm_eq_zero_iff hp (by simp)]

end ContinuousENorm

section ConstSMul

variable [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [NormSMulClass 𝕜 E]

variable {ε' : Type*} [TopologicalSpace ε'] [ESeminormedAddCommMonoid ε']
  [Module ℝ≥0 ε'] [ENormSMulClass ℝ≥0 ε'] [ContinuousConstSMul ℝ≥0 ε'] in
lemma wnorm_const_smul_le (hp : p ≠ 0) {f : α → ε'} (k : ℝ≥0) :
    wnorm (k • f) p μ ≤ ‖k‖ₑ * wnorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · by_cases k_zero : k = 0
    · simp [k_zero, wnorm]
    · simp [wnorm_of_not_aestronglyMeasurable hf, k_zero]
  by_cases ptop : p = ⊤
  · simpa [ptop, wnorm_top hf, wnorm_top (hf.const_smul k)] using eLpNormEssSup_const_nnreal_smul_le
  simp only [wnorm_eq_iSup_mul_distribution_rpow (hf.const_smul k) hp ptop,
    wnorm_eq_iSup_mul_distribution_rpow hf hp ptop, iSup_le_iff]
  by_cases k_zero : k = 0
  · simp [distribution, k_zero, toReal_pos hp ptop]
  simp only [distribution_smul_left k_zero]
  intro t
  rw [ENNReal.mul_iSup]
  have : t * distribution f (t / ‖k‖ₑ) μ ^ p.toReal⁻¹ =
      ‖k‖ₑ * ((t / ‖k‖ₑ) * distribution f (t / ‖k‖ₑ) μ ^ p.toReal⁻¹) := by
    nth_rewrite 1 [← mul_div_cancel₀ t k_zero]
    simp only [coe_mul, mul_assoc]
    congr
    exact coe_div k_zero
  rw [this]
  apply le_iSup_of_le (↑t / ↑‖k‖₊)
  apply le_of_eq
  congr <;> exact (coe_div k_zero).symm

lemma wnorm_const_smul_le' [IsBoundedSMul 𝕜 E] (hp : p ≠ 0) {f : α → E} (k : 𝕜) :
    wnorm (k • f) p μ ≤ ‖k‖ₑ * wnorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · by_cases k_zero : k = 0
    · simp [k_zero, wnorm]
    · simp [wnorm_of_not_aestronglyMeasurable hf, k_zero]
  have hkf : AEStronglyMeasurable (k • f) μ := aestronglyMeasurable_const.smul hf
  by_cases ptop : p = ⊤
  · simpa [ptop, wnorm_top hf, wnorm_top hkf] using eLpNormEssSup_const_smul_le
  simp only [wnorm_eq_iSup_mul_distribution_rpow hkf hp ptop,
    wnorm_eq_iSup_mul_distribution_rpow hf hp ptop, iSup_le_iff]
  by_cases k_zero : k = 0
  · simp [distribution, k_zero, toReal_pos hp ptop]
  simp only [distribution_smul_left' k_zero]
  intro t
  rw [ENNReal.mul_iSup]
  have knorm_ne_zero : ‖k‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr k_zero
  have : t * distribution f (t / ‖k‖ₑ) μ ^ p.toReal⁻¹ =
      ‖k‖ₑ * ((t / ‖k‖ₑ) * distribution f (t / ‖k‖ₑ) μ ^ p.toReal⁻¹) := by
    nth_rewrite 1 [← mul_div_cancel₀ t knorm_ne_zero]
    simp only [coe_mul, mul_assoc]
    congr
    exact coe_div knorm_ne_zero
  erw [this]
  apply le_iSup_of_le (↑t / ↑‖k‖₊)
  apply le_of_eq
  congr <;> exact (coe_div knorm_ne_zero).symm

end ConstSMul

end MeasureTheory
