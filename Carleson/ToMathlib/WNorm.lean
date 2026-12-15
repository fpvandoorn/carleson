module

public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Carleson.ToMathlib.Order.ConditionallyCompleteLattice.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.CompareExp
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Indicator
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Rearrangement
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.SMul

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
    wnorm f p μ = ⨆ t : ℝ≥0, t * distribution f t μ ^ p.toReal⁻¹ :=
  eLorentzNorm_exponent_top_right hf h₀ h

lemma wnorm_one (hf : AEStronglyMeasurable f μ) :
    wnorm f 1 μ = ⨆ t : ℝ≥0, t * distribution f t μ := by
  simp [wnorm_eq_iSup_mul_distribution_rpow hf one_ne_zero one_ne_top]

lemma wnorm_toReal_le {f : α → ℝ≥0∞} {p : ℝ≥0∞} :
    wnorm (ENNReal.toReal ∘ f) p μ ≤ wnorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLorentzNorm_mono_enorm_ae hf.ennreal_toReal <| .of_forall fun x ↦ by
      simpa [Real.enorm_eq_ofReal_abs] using ofReal_toReal_le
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
  simp [Real.enorm_eq_ofReal_abs, ofReal_toReal hx]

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
    wnorm (s.indicator fun _ ↦ a) p μ = ‖a‖ₑ * μ s ^ p.toReal⁻¹ := by
  rw [← eLorentzNorm_eq_wnorm,
    eLorentzNorm_indicator_const hs.nullMeasurableSet h₀ h₁ ENNReal.top_ne_zero]
  simp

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
    simp only [enorm_eq_self]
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
theorem MemWLp.ae_ne_top [TopologicalSpace ε] (hf : MemWLp f p μ)
    (hp_zero : p ≠ 0 := by positivity) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ ≠ ∞ :=
  MemLorentz.ae_ne_top hf hp_zero ENNReal.top_ne_zero

end ENorm

section ContinuousENorm

variable [TopologicalSpace ε] [ContinuousENorm ε] {f : α → ε}

lemma wnorm_le_eLpNorm (hf : AEStronglyMeasurable f μ) {p : ℝ≥0∞} :
    wnorm f p μ ≤ eLpNorm f p μ :=
  eLorentzNorm_exponent_top_right_le_eLpNorm hf

lemma MemLp.memWLp (hp : 0 < p) (hf : MemLp f p μ) : MemWLp f p μ :=
  memWLp_iff_memLorentz.mpr (MemLorentz.mono_exponent_right hp le_top (memLorentz_iff_memLp.mpr hf))

lemma wnorm_eq_zero_iff {f : α → ε} (hf : AEStronglyMeasurable f μ) (hp : p ≠ 0) :
    wnorm f p μ = 0 ↔ (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] 0 := by
  rw [← eLorentzNorm_eq_wnorm, ← eLorentzNorm_enorm _ hf, eLorentzNorm_eq_zero_iff hp (by simp)]

end ContinuousENorm

section ConstSMul

variable [NormedAddCommGroup E] [MulActionWithZero 𝕜 E] [NormSMulClass 𝕜 E]

variable {ε' : Type*} [TopologicalSpace ε'] [ESeminormedAddCommMonoid ε']
  [Module ℝ≥0 ε'] [ENormSMulClass ℝ≥0 ε'] [ContinuousConstSMul ℝ≥0 ε'] in
lemma wnorm_const_smul_le {f : α → ε'} (k : ℝ≥0) :
    wnorm (k • f) p μ ≤ ‖k‖ₑ * wnorm f p μ :=
  eLorentzNorm_const_smul_nnreal.le

omit [NormSMulClass 𝕜 E] in
lemma wnorm_const_smul_le' [IsBoundedSMul 𝕜 E] {f : α → E} (k : 𝕜) :
    wnorm (k • f) p μ ≤ ‖k‖ₑ * wnorm f p μ :=
  eLorentzNorm_const_smul_le

end ConstSMul

end MeasureTheory
