module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Basic
public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Defs
public import Carleson.ToMathlib.MeasureTheory.Measure.NNReal

/-!
# Basic properties of the decreasing rearrangement

## Main results

* Monotonicity and congruence in the function: `rearrangement_mono_enorm_ae`, `rearrangement_mono`,
  `rearrangement_congr_distribution`, `rearrangement_eq_mul_of_enorm_eq_mul`,
  `rearrangement_comp_fst`.
* `distribution_rearrangement`: `f^*` has the same distribution function as `f`;
  `measure_enorm_eq_eq_volume_rearrangement_eq` for level sets of infinite measure.
* Continuity: `continuousWithinAt_rearrangement` (right-continuity),
  `iSup_rearrangement_eq_rearrangement_zero`, `rearrangement_zero_eq_eLpNormEssSup`,
  `eLpNormEssSup_rearrangement`.
* Zero, sums, scalars and indicators: `rearrangement_zero`, `rearrangement_add_le`,
  `rearrangement_const_smul`, `rearrangement_indicator_le`, `rearrangement_indicator_const`,
  `support_rearrangement`.

## References

* Many statements were initially taken from
  https://github.com/fpvandoorn/BonnAnalysis/blob/master/BonnAnalysis/LorentzSpace.lean
-/

-- Upstreaming status: should go to mathlib after `distribution`.

@[expose] public section

noncomputable section

open ENNReal

namespace MeasureTheory

variable {α β ε ε' : Type*} {m : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {x y t : ℝ≥0∞}

section ENorm

variable [ENorm ε] [ENorm ε'] {f : α → ε} {g : α → ε'}

/-! ### Monotonicity and congruence in the function -/

lemma rearrangement_zero_of_ae_enorm_zero (h : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0) :
    rearrangement f x μ = 0 :=
  nonpos_iff_eq_zero.mp <| rearrangement_le_iff_distribution_le.mpr <|
    (distribution_zero_of_ae_enorm_zero h).le.trans zero_le

@[gcongr only] lemma rearrangement_mono_enorm_ae (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    rearrangement f x μ ≤ rearrangement g x μ :=
  sInf_le_sInf fun _ hσ ↦ (distribution_mono_enorm_ae h).trans hσ

@[gcongr only] lemma rearrangement_mono (h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ)
    (h2 : x ≤ y) : rearrangement f y μ ≤ rearrangement g x μ :=
  (rearrangement_mono_right h2).trans (rearrangement_mono_enorm_ae h1)

lemma rearrangement_congr_distribution {ν : Measure β} {g : β → ε'}
    (h : ∀ ⦃s⦄, distribution f s μ = distribution g s ν) :
    rearrangement f t μ = rearrangement g t ν := by
  simp_rw [rearrangement, h]

/-- If `‖g‖ₑ = c * ‖f‖ₑ`, then `g^* = c * f^*`. -/
lemma rearrangement_eq_mul_of_enorm_eq_mul {c : ℝ≥0∞} (hfg : ∀ x, ‖g x‖ₑ = c * ‖f x‖ₑ) :
    rearrangement g t μ = c * rearrangement f t μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_mul]
    exact rearrangement_zero_of_ae_enorm_zero (ae_of_all _ fun x ↦ by simp [hfg x])
  refine eq_of_forall_ge_iff fun y ↦ ?_
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  rw [rearrangement_le_iff_distribution_le, distribution_eq_of_enorm_eq_mul (.inl hc) (.inr hy) hfg,
    ← rearrangement_le_iff_distribution_le, ENNReal.le_div_iff_mul_le (.inl hc) (.inr hy),
    mul_comm]

lemma rearrangement_comp_fst {ν : Measure β} [IsProbabilityMeasure ν] :
    rearrangement (fun x : α × β ↦ f x.1) t (μ.prod ν) = rearrangement f t μ :=
  rearrangement_congr_distribution fun s ↦ by rw [distribution_comp_fst, measure_univ, mul_one]

/-! ### Equimeasurability and continuity -/

@[simp]
lemma distribution_rearrangement :
    distribution (rearrangement f · μ) t volume = distribution f t μ := by
  have : {x | t < ‖rearrangement f x μ‖ₑ} = Set.Iio (distribution f t μ) := by
    ext x
    simp [lt_rearrangement_iff_lt_distribution]
  rw [distribution, this, ENNReal.volume_Iio]

/-- If `‖f‖ₑ` takes the value `a` on a set of infinite measure and the distribution function of `f`
is finite at `a`, then `f^*` takes the value `a` on a set of infinite measure. -/
lemma measure_enorm_eq_eq_volume_rearrangement_eq {a : ℝ≥0∞}
    (ha : distribution f a μ ≠ ∞) (h : μ {x | ‖f x‖ₑ = a} = ⊤) :
    volume {x | rearrangement f x μ = a} = ⊤ := by
  have hlt (b : ℝ≥0∞) (hb : b < a) : distribution f b μ = ∞ :=
    top_le_iff.mp (h ▸ measure_mono fun x (hx : ‖f x‖ₑ = a) ↦ (show b < ‖f x‖ₑ from hx ▸ hb))
  have hsub : Set.Ico (distribution f a μ) ∞ ⊆ {x | rearrangement f x μ = a} := by
    intro x ⟨hx₁, hx₂⟩
    refine le_antisymm (rearrangement_le_iff_distribution_le.mpr hx₁)
      (le_of_forall_lt fun b hb ↦ ?_)
    rw [lt_rearrangement_iff_lt_distribution, hlt b hb]
    exact hx₂
  refine top_le_iff.mp ((measure_mono hsub).trans' ?_)
  rw [ENNReal.volume_Ico, ENNReal.top_sub ha]

-- Lemma 1.1.22 of [Ian Tice]
lemma continuousWithinAt_rearrangement :
    ContinuousWithinAt (rearrangement f · μ) (Set.Ici x) x := by
  refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [gt_mem_nhds (lt_rearrangement_iff_lt_distribution.mp hy)] with b hb _
    exact lt_rearrangement_iff_lt_distribution.mpr hb
  · filter_upwards [self_mem_nhdsWithin] with b (hb : x ≤ b)
    exact (rearrangement_mono_right hb).trans_lt hy

-- Lemma 1.1.22 of [Ian Tice]
lemma iSup_rearrangement_eq_rearrangement_zero :
    ⨆ t > 0, rearrangement f t μ = rearrangement f 0 μ := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  simp only [iSup_le_iff, rearrangement_le_iff_distribution_le]
  exact ⟨fun h ↦ le_of_forall_gt_imp_ge_of_dense h, fun h _ _ ↦ h.trans zero_le⟩

-- Lemma 1.1.22 of [Ian Tice]
lemma rearrangement_zero_eq_eLpNormEssSup : rearrangement f 0 μ = eLpNormEssSup f μ := by
  simp [eLpNormEssSup, essSup, rearrangement, distribution, Filter.limsup_eq, ae_iff]

lemma eLpNormEssSup_rearrangement :
    eLpNormEssSup (rearrangement f · μ) volume = eLpNormEssSup f μ := by
  rw [← rearrangement_zero_eq_eLpNormEssSup, ← rearrangement_zero_eq_eLpNormEssSup]
  exact rearrangement_congr_distribution fun _ ↦ distribution_rearrangement

end ENorm

section ESeminormedAddMonoid

variable [TopologicalSpace ε] [ESeminormedAddMonoid ε] {f g : α → ε}

/-! ### Zero, sums and indicators -/

lemma rearrangement_eq_zero_of_ae_zero (h : f =ᵐ[μ] 0) : rearrangement f x μ = 0 := by
  apply rearrangement_zero_of_ae_enorm_zero
  filter_upwards [h] with x hx using (by simp [hx])

@[simp] lemma rearrangement_zero : rearrangement (0 : α → ε) x μ = 0 :=
  rearrangement_eq_zero_of_ae_zero ae_eq_rfl

lemma rearrangement_add_le :
    rearrangement (f + g) (x + y) μ ≤ rearrangement f x μ + rearrangement g y μ := by
  apply csInf_le'
  apply le_trans distribution_add_le
  exact add_le_add distribution_rearrangement_le distribution_rearrangement_le

-- Lemma 1.1.24 of [Ian Tice]
lemma rearrangement_indicator_le {X : Set α} :
    rearrangement (X.indicator f) x μ ≤ (Set.Iio (μ X)).indicator (rearrangement f · μ) x := by
  rw [rearrangement_le_iff_distribution_le, Set.indicator_apply]
  split_ifs with hx
  · refine (distribution_mono_enorm fun a ↦ ?_).trans distribution_rearrangement_le
    by_cases ha : a ∈ X <;> simp [ha]
  · exact distribution_indicator_le_measure.trans (not_lt.mp hx)

@[simp]
lemma rearrangement_indicator_const {s : Set α} {a : ε} :
    rearrangement (s.indicator fun _ ↦ a) x μ = (Set.Iio (μ s)).indicator (fun _ ↦ ‖a‖ₑ) x := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [rearrangement_le_iff_distribution_le, distribution_indicator_const]
  by_cases hc : c < ‖a‖ₑ
  · by_cases hx : x < μ s
    · simp [hc, hx, hx.not_ge, hc.not_ge]
    · simp [hc, hx, not_lt.mp hx]
  · by_cases hx : x < μ s <;> simp [hc, hx, not_lt.mp hc]

lemma rearrangement_indicator_setOf_lt_enorm :
    rearrangement ({y | t < ‖f y‖ₑ}.indicator f) x μ
      = {y | t < ‖rearrangement f y μ‖ₑ}.indicator (rearrangement f · μ) x := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [rearrangement_le_iff_distribution_le, distribution_indicator_setOf_lt_enorm, inf_le_iff,
    Set.indicator_apply]
  simp only [enorm_eq_self, Set.mem_ofPred_eq]
  split_ifs with h
  · rw [rearrangement_le_iff_distribution_le, or_iff_right]
    exact (lt_rearrangement_iff_lt_distribution.mp h).not_ge
  · rw [lt_rearrangement_iff_lt_distribution, not_lt] at h
    simp [h]

lemma rearrangement_indicator_compl_setOf_lt_enorm (hf : AEStronglyMeasurable f μ)
    (ht : distribution f t μ ≠ ∞) :
    rearrangement ({y | t < ‖f y‖ₑ}ᶜ.indicator f) x μ
      = rearrangement f (x + distribution f t μ) μ := by
  simp_rw [rearrangement, distribution_indicator_compl_setOf_lt_enorm hf ht, tsub_le_iff_right]

end ESeminormedAddMonoid

section ENormedAddMonoid

variable [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}

@[simp]
lemma support_rearrangement : (rearrangement f · μ).support = Set.Iio (μ f.support) := by
  ext x
  simp only [Function.mem_support, ne_eq, Set.mem_Iio]
  rw [← distribution_zero_eq_measure_support, ← lt_rearrangement_iff_lt_distribution]
  simp [pos_iff_ne_zero]

lemma ae_eq_zero_of_rearrangement_ae_eq_zero (h : (fun t ↦ rearrangement f t μ) =ᵐ[volume] 0) :
    f =ᵐ[μ] 0 := by
  change volume (rearrangement f · μ).support = 0 at h
  rwa [support_rearrangement, ENNReal.volume_Iio] at h

end ENormedAddMonoid

section SMul

variable {𝕜 : Type*} [ENorm ε] [ENorm 𝕜] [SMul 𝕜 ε] [ENormSMulClass 𝕜 ε] {f : α → ε}

lemma rearrangement_const_smul {c : 𝕜} :
    rearrangement (c • f) t μ = ‖c‖ₑ * rearrangement f t μ :=
  rearrangement_eq_mul_of_enorm_eq_mul fun x ↦ enorm_smul c (f x)

end SMul

end MeasureTheory
