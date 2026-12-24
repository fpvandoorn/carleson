module

public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.CompareExp
public import Carleson.ToMathlib.MeasureTheory.Function.LorentzSeminorm.Rearrangement
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Carleson.ToMathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.SetLIntegral
public import Carleson.ToMathlib.MeasureTheory.Integral.Misc
public import Carleson.ToMathlib.RealInterpolation.InterpolatedExponents

/-!
# Triangle inequality for `Lorentz`-seminorm

In this file we prove several versions of the triangle inequality for the `Lorentz` seminorm,
as well as simple corollaries.
-/

@[expose] public section

-- Upstreaming status: statements should be checked to closely match the corresponding statements
-- for `eLpNorm`; proofs might still need some cleanup

open Filter
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {α ε : Type*} {m : MeasurableSpace α}
  [TopologicalSpace ε] [ESeminormedAddMonoid ε]
  {p q : ℝ≥0∞} {μ : Measure α} {f g : α → ε}

open ENNReal in
private theorem eLorentzNorm_add_le_two_rpow_mul [ContinuousAdd ε] :
    eLorentzNorm (f + g) p q μ ≤
      2 ^ p.toReal⁻¹ * LpAddConst q * (eLorentzNorm f p q μ + eLorentzNorm g p q μ) := by
  have hC : 2 ^ p.toReal⁻¹ * LpAddConst q ≠ 0 :=
    mul_ne_zero (by simp) (zero_lt_one.trans_le one_le_LpAddConst).ne'
  by_cases hf : AEStronglyMeasurable f μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hf, mul_top hC]
  by_cases hg : AEStronglyMeasurable g μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hg, mul_top hC]
  simp only [eLorentzNorm, hf, hg, hf.add hg, ↓reduceIte]
  split_ifs with p_zero p_top q_zero q_top
  · simp
  · simp
  · simp only [LpAddConst, p_top, toReal_top, _root_.inv_zero, rpow_zero, q_top, Set.mem_Ioo,
      zero_lt_top, not_top_lt, and_false, ↓reduceIte, mul_one, one_mul]
    exact eLpNormEssSup_add_le
  · simp only [p_top, toReal_top, _root_.inv_zero, rpow_zero, one_mul]
    rw [← mul_add, ← mul_assoc, ENNReal.mul_top]
    · gcongr
      exact eLpNormEssSup_add_le
    rw [LpAddConst]
    split_ifs <;> simp
  rw [eLorentzNorm'_eq_eLpNorm_rearrangement p_zero p_top]
  have h2 (f : α → ε) :
      (fun t : ℝ≥0 ↦ (2 * (t : ℝ≥0∞)) ^ p⁻¹.toReal * rearrangement f (2 * t / 2) μ) =
        (2 : ℝ≥0∞) ^ p⁻¹.toReal • fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p⁻¹.toReal * rearrangement f t μ := by
    ext t
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by simp), Pi.smul_apply, smul_eq_mul, mul_assoc,
      mul_div_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  calc _
    _ ≤ eLpNorm (fun (t : ℝ≥0) ↦
          ↑t ^ p⁻¹.toReal * (rearrangement f (t / 2) μ + rearrangement g (t / 2) μ))
          q (volume.withDensity (fun (t : ℝ≥0) ↦ t⁻¹)) := by
      apply eLpNorm_mono_enorm (by fun_prop)
      intro t
      simp only [ENNReal.toReal_inv, enorm_eq_self]
      gcongr
      convert! rearrangement_add_le
      simp
    _ ≤ LpAddConst q *
        (eLpNorm (fun (t : ℝ≥0) ↦ ↑t ^ p⁻¹.toReal * rearrangement f (t / 2) μ) q
            (volume.withDensity (fun (t : ℝ≥0) ↦ t⁻¹)) +
          eLpNorm (fun (t : ℝ≥0) ↦ ↑t ^ p⁻¹.toReal * rearrangement g (t / 2) μ) q
            (volume.withDensity (fun (t : ℝ≥0) ↦ t⁻¹))) := by
      simp_rw [mul_add (_ ^ _)]
      apply eLpNorm_add_le'
    _ = LpAddConst q * 2 ^ p.toReal⁻¹ *
        (eLpNorm (fun (t : ℝ≥0) ↦ ↑t ^ p⁻¹.toReal * rearrangement f t μ) q
            (volume.withDensity (fun (t : ℝ≥0) ↦ t⁻¹)) +
          eLpNorm (fun (t : ℝ≥0) ↦ ↑t ^ p⁻¹.toReal * rearrangement g t μ) q
            (volume.withDensity (fun (t : ℝ≥0) ↦ t⁻¹))) := by
      rw [mul_assoc]
      congr
      rw [← eLpNorm_withDensity_scale_constant' (a := 2) (by fun_prop) (by norm_num)]
      nth_rw 2 [← eLpNorm_withDensity_scale_constant' (a := 2) (by fun_prop) (by norm_num)]
      simp only [coe_mul, coe_ofNat]
      rw [h2, h2, eLpNorm_const_smul'' (by simp), eLpNorm_const_smul'' (by simp), ← mul_add,
        toReal_inv]
    _ = 2 ^ p.toReal⁻¹ * LpAddConst q * (eLorentzNorm' f p q μ + eLorentzNorm' g p q μ) := by
      rw [mul_comm (LpAddConst q), eLorentzNorm'_eq_eLpNorm_rearrangement p_zero p_top,
        eLorentzNorm'_eq_eLpNorm_rearrangement p_zero p_top]

/-- The function `k` in the proof of Theorem 6.7 in https://doi.org/10.1007/978-3-319-30034-4 -/
private noncomputable def lorentzHelper (f : α → ε) (p q : ℝ≥0∞) (μ : Measure α) : ℝ≥0 → ℝ≥0∞ :=
  eLorentzNorm' f p q μ ^ (1 - q.toReal) •
    (fun (t : ℝ≥0) ↦ (t ^ (p⁻¹.toReal - q⁻¹.toReal) * rearrangement f t μ) ^ (q.toReal - 1))

private lemma eLpNorm_lorentzHelper (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤)
    (one_le_q : 1 ≤ q) (q_ne_top : q ≠ ⊤)
    (hf : eLorentzNorm' f p q μ ≠ 0) (hf' : eLorentzNorm' f p q μ ≠ ⊤) :
    eLpNorm (lorentzHelper f p q μ) q.conjExponent = 1 := by
  have q_ne_zero : q ≠ 0 := by aesop
  have hq := ENNReal.HolderConjugate.conjExponent one_le_q
  have q'_ne_zero : q.conjExponent ≠ 0 := hq.symm.ne_zero
  by_cases q_ne_one : q = 1
  · rw [lorentzHelper, q_ne_one]
    simp only [ENNReal.toReal_one, sub_self, ENNReal.rpow_zero, ENNReal.toReal_inv, inv_one,
      one_smul]
    convert eLpNorm_exponent_top aestronglyMeasurable_const
    · exact ENNReal.HolderConjugate.conjExponent_eq
    rw [eLpNormEssSup_const _ (NeZero.ne volume)]
    simp
  have q_sub_one : ¬q - 1 = 0 := by
    rw [tsub_eq_zero_iff_le]
    contrapose q_ne_one
    exact le_antisymm q_ne_one one_le_q
  have q'_ne_top : q.conjExponent ≠ ⊤ := hq.symm.ne_top_iff_ne_one.mpr q_ne_one
  rw [lorentzHelper, eLpNorm_const_smul''' (by fun_prop)]
  rw [eLorentzNorm'_eq_eLpNorm_rearrangement' p_ne_zero p_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal q_ne_zero q_ne_top (by fun_prop),
    eLpNorm_eq_lintegral_rpow_enorm_toReal q'_ne_zero q'_ne_top (by fun_prop)] at *
  simp only [ENNReal.toReal_inv, enorm_eq_self, one_div] at *
  rw [← ENNReal.rpow_mul]
  simp_rw [← ENNReal.rpow_mul]
  have : ((q.toReal - 1) * q.conjExponent.toReal) = q.toReal := by
    rw [ENNReal.conjExponent, ENNReal.toReal_add (by simp)
          (by simp only [ne_eq, ENNReal.inv_eq_top]; assumption),
        ENNReal.toReal_inv, ENNReal.toReal_sub_of_le one_le_q q_ne_top]
    simp only [ENNReal.toReal_one]
    rw [mul_add, mul_one, mul_inv_cancel₀, sub_add_cancel]
    contrapose q_ne_one
    rw [sub_eq_zero] at q_ne_one
    rw [← ENNReal.ofReal_toReal q_ne_top, q_ne_one, ENNReal.ofReal_one]
  rw [this]
  rw [← ENNReal.rpow_add]
  · convert ENNReal.rpow_zero
    rw [ENNReal.conjExponent, ENNReal.toReal_add (by simp)
          (by simp only [ne_eq, ENNReal.inv_eq_top]; assumption),
        ENNReal.toReal_inv, ENNReal.toReal_sub_of_le one_le_q q_ne_top]
    simp only [ENNReal.toReal_one]
    grind
  · contrapose hf
    rw [hf, ENNReal.zero_rpow_of_pos]
    exact inv_pos.mpr (ENNReal.toReal_pos q_ne_zero q_ne_top)
  · contrapose hf'
    rw [hf', ENNReal.top_rpow_of_pos]
    exact inv_pos.mpr (ENNReal.toReal_pos q_ne_zero q_ne_top)

private theorem antitone_rpow_inv_sub_inv (q_le_p : q ≤ p) (q_ne_zero : q ≠ 0) :
    Antitone fun x : ℝ≥0 ↦ (x : ℝ≥0∞) ^ (p.toReal⁻¹ - q.toReal⁻¹) := fun _ _ h ↦
  ENNReal.rpow_le_rpow_of_nonpos
    (by linarith [ENNReal.toReal_inv_sub_toReal_inv_nonneg q_ne_zero q_le_p]) (by exact_mod_cast h)

private lemma antitone_lorentzHelper (hq : 1 ≤ q) (q_le_p : q ≤ p) (p_top : p ≠ ⊤) :
    Antitone (lorentzHelper f p q μ) := by
  intro x y h
  simp only [lorentzHelper, ENNReal.toReal_inv, Pi.smul_apply, smul_eq_mul]
  gcongr 2
  · simp only [sub_nonneg]
    apply ENNReal.one_le_toReal hq (q_le_p.trans_lt p_top.lt_top)
  · gcongr 1
    · exact antitone_rpow_inv_sub_inv q_le_p (zero_lt_one.trans_le hq).ne' h
    · apply rearrangement_mono_right (by simpa)

@[fun_prop]
private lemma lorentzHelper_measurable : Measurable (lorentzHelper f p q μ) := by
  rw [lorentzHelper]
  fun_prop

private lemma eLorentzNorm'_eq_lintegral_lorentzHelper_mul (p_ne_zero : p ≠ 0) (p_ne_top : p ≠ ⊤)
    (hq : 1 ≤ q) (q_ne_top : q ≠ ⊤) (f_ne_top : eLorentzNorm' f p q μ ≠ ⊤) :
    eLorentzNorm' f p q μ =
      eLpNorm (lorentzHelper f p q μ *
        fun (t : ℝ≥0) ↦ t ^ (p⁻¹.toReal - q⁻¹.toReal) * rearrangement f t μ) 1 := by
  have h (x : ℝ≥0∞) : x ^ (q.toReal - 1) * x = ‖x‖ₑ ^ q.toReal := by
    rw [enorm_eq_self]
    nth_rw 2 [← ENNReal.rpow_one x]
    rw [← ENNReal.rpow_add_of_nonneg _ _
      (sub_nonneg.2 (ENNReal.one_le_toReal hq q_ne_top.lt_top)) zero_le_one, sub_add_cancel]
  simp only [lorentzHelper, Algebra.smul_mul_assoc]
  rw [eLpNorm_const_smul''' (by fun_prop), Pi.mul_def]
  simp_rw [h]
  rw [eLpNorm_enorm_rpow _ (by fun_prop) (ENNReal.toReal_pos (by aesop) q_ne_top), one_mul,
    ENNReal.ofReal_toReal q_ne_top, ← eLorentzNorm'_eq_eLpNorm_rearrangement' p_ne_zero p_ne_top,
    ← ENNReal.rpow_add_of_add_pos f_ne_top _ _ (by simp)]
  simp

open ENNReal in
/-- The triangle inequality for the Lorentz seminorm, for `1 ≤ q ≤ p` and a σ-finite measure.
See `eLorentzNorm_add_le` for the general version. -/
private theorem eLorentzNorm_add_le_of_sigmaFinite [SigmaFinite μ] [ContinuousAdd ε]
    (one_le_q : 1 ≤ q) (q_le_p : q ≤ p) :
    eLorentzNorm (f + g) p q μ ≤ eLorentzNorm f p q μ + eLorentzNorm g p q μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hf]
  by_cases hg : AEStronglyMeasurable g μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hg]
  simp only [eLorentzNorm, hf, hg, hf.add hg, ↓reduceIte]
  split_ifs with p_zero p_top q_zero q_top
  · simp
  · simp
  · exact eLpNormEssSup_add_le
  · rw [← mul_add]
    gcongr
    exact eLpNormEssSup_add_le
  have q_top : q ≠ ⊤ := by aesop
  by_cases hfg : eLorentzNorm' (f + g) p q μ = 0
  · rw [hfg]
    simp
  by_cases hfg' : eLorentzNorm' (f + g) p q μ = ⊤
  · have := eLorentzNorm_add_le_two_rpow_mul (p := p) (q := q) (f := f) (g := g) (μ := μ)
    rw [eLorentzNorm_eq_eLorentzNorm' p_zero p_top (hf.add hg),
        eLorentzNorm_eq_eLorentzNorm' p_zero p_top hf,
        eLorentzNorm_eq_eLorentzNorm' p_zero p_top hg, hfg'] at this
    simp only [top_le_iff] at this
    rw [mul_eq_top] at this
    rcases this with ⟨_, h⟩ | ⟨h, _⟩
    · rw [h]
      simp
    · contrapose! h
      apply mul_ne_top (by simp) (LpAddConst_lt_top _).ne
  rw [eLorentzNorm'_eq_lintegral_lorentzHelper_mul p_zero p_top one_le_q q_top hfg']
  calc _
    _ ≤ eLpNorm (lorentzHelper (f + g) p q μ * fun (t : ℝ≥0) ↦
          t ^ (p⁻¹.toReal - q⁻¹.toReal) * (rearrangement f t μ + rearrangement g t μ)) 1 := by
      rw [eLpNorm_one_eq_lintegral_enorm (by fun_prop),
        eLpNorm_one_eq_lintegral_enorm (by fun_prop)]
      simp only [toReal_inv, Pi.mul_apply, enorm_eq_self]
      simp_rw [← mul_assoc]
      apply lintegral_antitone_mul_le (by fun_prop) (by fun_prop)
      · intro t
        apply (le_lintegral_add _ _).trans'
        have := setLIntegral_Iio_rearrangement_add_le hf hg (t := t)
        rw [setLIntegral_ennreal_eq_setLintegral_of_nnreal measurableSet_Iio,
            setLIntegral_ennreal_eq_setLintegral_of_nnreal measurableSet_Iio,
            setLIntegral_ennreal_eq_setLintegral_of_nnreal measurableSet_Iio] at this
        convert this <;> aesop
      · exact (antitone_lorentzHelper one_le_q q_le_p p_top).mul'
          (antitone_rpow_inv_sub_inv q_le_p (zero_lt_one.trans_le one_le_q).ne')
    _ ≤ eLpNorm (lorentzHelper (f + g) p q μ * fun (t : ℝ≥0) ↦
            t ^ (p⁻¹.toReal - q⁻¹.toReal) * rearrangement f t μ) 1 +
          eLpNorm (lorentzHelper (f + g) p q μ * fun (t : ℝ≥0) ↦
            t ^ (p⁻¹.toReal - q⁻¹.toReal) * rearrangement g t μ) 1 := by
      apply (eLpNorm_add_le le_rfl).trans'
      apply le_of_eq
      congr
      rw [← mul_add]
      congr with t
      simp only [Pi.add_apply, mul_add]
    _ ≤ eLpNorm (lorentzHelper (f + g) p q μ) q.conjExponent *
            eLpNorm (fun (t : ℝ≥0) ↦ t ^ (p⁻¹.toReal - q⁻¹.toReal) * rearrangement f t μ) q +
          eLpNorm (lorentzHelper (f + g) p q μ) q.conjExponent *
            eLpNorm (fun (t : ℝ≥0) ↦ t ^ (p⁻¹.toReal - q⁻¹.toReal) * rearrangement g t μ) q := by
      gcongr <;>
      · exact eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal (by fun_prop) (by fun_prop)
          (hpqr := (HolderConjugate.conjExponent one_le_q).symm)
    _ = eLorentzNorm' f p q μ + eLorentzNorm' g p q μ := by
      rw [eLpNorm_lorentzHelper p_zero p_top one_le_q q_top hfg hfg', one_mul, one_mul,
        ← eLorentzNorm'_eq_eLpNorm_rearrangement' p_zero p_top,
        ← eLorentzNorm'_eq_eLpNorm_rearrangement' p_zero p_top]

/-- The triangle inequality for strongly measurable functions of finite Lorentz seminorm, for
`p < ∞`. The set where `f` or `g` is nonzero is σ-finite, since the distribution functions of `f`
and `g` are finite on `(0, ∞)`. Restricting `μ` to this set does not change the seminorms, which
reduces the inequality to the σ-finite case. -/
private theorem eLorentzNorm_add_le_of_stronglyMeasurable [ContinuousAdd ε] (one_le_q : 1 ≤ q)
    (q_le_p : q ≤ p) (p_ne_top : p ≠ ∞) (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hf' : eLorentzNorm f p q μ ≠ ∞) (hg' : eLorentzNorm g p q μ ≠ ∞) :
    eLorentzNorm (f + g) p q μ ≤ eLorentzNorm f p q μ + eLorentzNorm g p q μ := by
  have q_ne_zero : q ≠ 0 := (zero_lt_one.trans_le one_le_q).ne'
  have p_ne_zero : p ≠ 0 := (zero_lt_one.trans_le (one_le_q.trans q_le_p)).ne'
  have hn (n : ℕ) : ((n : ℝ≥0∞))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  set S : ℕ → Set α := fun n ↦ {x | (n : ℝ≥0∞)⁻¹ < ‖f x‖ₑ} ∪ {x | (n : ℝ≥0∞)⁻¹ < ‖g x‖ₑ}
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    (hf.enorm measurableSet_Ioi).union (hg.enorm measurableSet_Ioi)
  have hSfin (n : ℕ) : μ (S n) < ∞ :=
    (measure_union_le _ _).trans_lt <| ENNReal.add_lt_top.2
      ⟨MemLorentz.distribution_lt_top hf'.lt_top p_ne_zero p_ne_top q_ne_zero (hn n),
        MemLorentz.distribution_lt_top hg'.lt_top p_ne_zero p_ne_top q_ne_zero (hn n)⟩
  set T := ⋃ n, S n
  have hT : MeasurableSet T := MeasurableSet.iUnion hSm
  have hmemT (x : α) (hx : ‖f x‖ₑ ≠ 0 ∨ ‖g x‖ₑ ≠ 0) : x ∈ T := by
    rcases hx with hx | hx
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      exact Set.mem_iUnion.2 ⟨n, Or.inl hn⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      exact Set.mem_iUnion.2 ⟨n, Or.inr hn⟩
  have : SigmaFinite (μ.restrict T) := by
    refine Measure.sigmaFinite_of_countable (S := insert Tᶜ (Set.range S))
      ((Set.countable_range S).insert _) ?_ ?_
    · rintro s (rfl | ⟨n, rfl⟩)
      · rw [Measure.restrict_apply hT.compl, Set.compl_inter_self, measure_empty]
        exact ENNReal.zero_lt_top
      · exact (Measure.restrict_apply_le _ _).trans_lt (hSfin n)
    · rw [Set.sUnion_insert, Set.sUnion_range, Set.compl_union_self]
  have hfg : AEStronglyMeasurable (f + g) μ :=
    hf.aestronglyMeasurable.add hg.aestronglyMeasurable
  rw [← eLorentzNorm_restrict_eq_of_enorm_support_subset hfg fun x hx ↦ hmemT x ?_,
    ← eLorentzNorm_restrict_eq_of_enorm_support_subset hf.aestronglyMeasurable
      fun x hx ↦ hmemT x (.inl hx),
    ← eLorentzNorm_restrict_eq_of_enorm_support_subset hg.aestronglyMeasurable
      fun x hx ↦ hmemT x (.inr hx)]
  · exact eLorentzNorm_add_le_of_sigmaFinite one_le_q q_le_p
  · by_contra h
    push Not at h
    exact hx (le_antisymm ((enorm_add_le (f x) (g x)).trans (by simp [h.1, h.2])) zero_le)

/-- The triangle inequality for the Lorentz seminorm, for `1 ≤ q ≤ p`. -/
theorem eLorentzNorm_add_le [ContinuousAdd ε] (one_le_q : 1 ≤ q) (q_le_p : q ≤ p) :
    eLorentzNorm (f + g) p q μ ≤ eLorentzNorm f p q μ + eLorentzNorm g p q μ := by
  by_cases hf : AEStronglyMeasurable f μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hf]
  by_cases hg : AEStronglyMeasurable g μ; swap
  · simp [eLorentzNorm_of_not_aestronglyMeasurable hg]
  rcases eq_or_ne p ∞ with rfl | p_ne_top
  · -- the case `p = ∞` only involves essential suprema
    simp only [eLorentzNorm, hf, hg, hf.add hg, ↓reduceIte, ENNReal.top_ne_zero]
    split_ifs
    · simp
    · exact eLpNormEssSup_add_le
    · rw [← mul_add]
      gcongr
      exact eLpNormEssSup_add_le
  by_cases hf' : eLorentzNorm f p q μ = ∞
  · simp [hf']
  by_cases hg' : eLorentzNorm g p q μ = ∞
  · simp [hg']
  rw [eLorentzNorm_congr_ae hf.ae_eq_mk] at hf' ⊢
  rw [eLorentzNorm_congr_ae hg.ae_eq_mk] at hg' ⊢
  rw [eLorentzNorm_congr_ae (hf.ae_eq_mk.add hg.ae_eq_mk)]
  exact eLorentzNorm_add_le_of_stronglyMeasurable one_le_q q_le_p p_ne_top
    hf.stronglyMeasurable_mk hg.stronglyMeasurable_mk hf' hg'

open ENNReal

/-- A constant for the inequality `‖f + g‖_{L^{p,q}} ≤ C * (‖f‖_{L^{p,q}} + ‖g‖_{L^{p,q}})`.
It is equal to `1` if `p = 0` or `1 ≤ r ≤ p`, and to `2 ^ (1 / p) * LpAddConst r` otherwise. -/
noncomputable def LorentzAddConst (p r : ℝ≥0∞) : ℝ≥0∞ :=
  if p = 0 ∨ r ∈ Set.Icc 1 p then 1 else 2 ^ p.toReal⁻¹ * LpAddConst r

theorem LorentzAddConst_of_mem_Icc (hr : q ∈ Set.Icc 1 p) : LorentzAddConst p q = 1 := by
  rw [LorentzAddConst, ite_eq_left]
  right
  assumption

theorem LorentzAddConst_zero : LorentzAddConst 0 q = 1 := by
  rw [LorentzAddConst, ite_eq_left]
  left
  rfl

theorem LorentzAddConst_lt_top : LorentzAddConst p q < ∞ := by
  rw [LorentzAddConst]
  split_ifs
  · exact ENNReal.one_lt_top
  · apply ENNReal.mul_lt_top _ (LpAddConst_lt_top _)
    exact ENNReal.rpow_lt_top_of_nonneg (by simp) (by norm_num)

lemma eLorentzNorm_add_le' [ContinuousAdd ε] :
    eLorentzNorm (f + g) p q μ
      ≤ LorentzAddConst p q * (eLorentzNorm f p q μ + eLorentzNorm g p q μ) := by
  rw [LorentzAddConst]
  split_ifs with h
  · rw [one_mul]
    rcases h with p_zero | hr
    · by_cases hf : AEStronglyMeasurable f μ; swap
      · simp [eLorentzNorm_of_not_aestronglyMeasurable hf]
      by_cases hg : AEStronglyMeasurable g μ; swap
      · simp [eLorentzNorm_of_not_aestronglyMeasurable hg]
      simp [p_zero, hf.add hg]
    exact eLorentzNorm_add_le hr.1 hr.2
  · apply eLorentzNorm_add_le_two_rpow_mul

lemma eLorentzNorm_add_lt_top [ContinuousAdd ε] (hf : MemLorentz f p q μ)
    (hg : MemLorentz g p q μ) :
    eLorentzNorm (f + g) p q μ < ⊤ := by
  calc
    eLorentzNorm (f + g) p q μ ≤
        LorentzAddConst p q * (eLorentzNorm f p q μ + eLorentzNorm g p q μ) :=
      eLorentzNorm_add_le'
    _ < ∞ := by
      apply ENNReal.mul_lt_top LorentzAddConst_lt_top
      exact ENNReal.add_lt_top.2 ⟨hf, hg⟩

lemma MemLorentz.add [ContinuousAdd ε] (hf : MemLorentz f p q μ)
    (hg : MemLorentz g p q μ) : MemLorentz (f + g) p q μ :=
  eLorentzNorm_add_lt_top hf hg

--currently unused
open ENNReal in
theorem eLorentzNorm_add_le_of_disjoint_support [ContinuousAdd ε]
    (h : Disjoint f.support g.support) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLorentzNorm (f + g) p q μ
      ≤ (LpAddConst p) * (LpAddConst q) * (eLorentzNorm f p q μ + eLorentzNorm g p q μ) := by
  simp only [eLorentzNorm, hf, hg, hf.add hg, ↓reduceIte]
  have : eLpNormEssSup (f + g) μ ≤
      LpAddConst p * LpAddConst q * (eLpNormEssSup f μ + eLpNormEssSup g μ) := by
    apply eLpNormEssSup_add_le.trans
    nth_rw 1 [← one_mul (_ + _)]
    gcongr
    rw [← one_mul 1]
    gcongr <;> exact one_le_LpAddConst
  split_ifs with p_zero p_top q_zero q_top
  · simp
  · simp
  · exact this
  · rw [← mul_add, ← mul_assoc, mul_comm _ ⊤, mul_assoc]
    gcongr
  · simp only [eLorentzNorm']
    rw [← mul_add, ← mul_assoc, mul_comm (LpAddConst _ * _), mul_assoc]
    gcongr
    rw [mul_comm (LpAddConst _), mul_assoc, mul_add,
        ← eLpNorm_const_smul'' (LpAddConst_lt_top _).ne,
        ← eLpNorm_const_smul'' (LpAddConst_lt_top _).ne]
    apply (eLpNorm_add_le' _).trans'
    apply eLpNorm_mono_enorm (by fun_prop)
    intro t
    simp only [toReal_inv, enorm_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, ← mul_add, ← mul_assoc, mul_comm (LpAddConst _), mul_assoc]
    gcongr
    apply (ENNReal.rpow_add_le_mul_rpow_add_rpow'' _ _ ).trans_eq'
    congr
    rw [distribution_add_of_disjoint_support h hg]

section Sub

variable {E : Type*} [NormedAddCommGroup E]

theorem eLorentzNorm_sub_le' (f g : α → E) :
    eLorentzNorm (f - g) p q μ
      ≤ LorentzAddConst p q * (eLorentzNorm f p q μ + eLorentzNorm g p q μ) := by
  simpa only [sub_eq_add_neg, eLorentzNorm_neg] using eLorentzNorm_add_le' (f := f) (g := -g)

theorem eLorentzNorm_sub_le (f g : α → E) (one_le_q : 1 ≤ q) (q_le_p : q ≤ p) :
    eLorentzNorm (f - g) p q μ ≤ eLorentzNorm f p q μ + eLorentzNorm g p q μ := by
  simpa only [sub_eq_add_neg, eLorentzNorm_neg] using
    eLorentzNorm_add_le (f := f) (g := -g) one_le_q q_le_p

theorem MemLorentz.sub {f g : α → E} (hf : MemLorentz f p q μ) (hg : MemLorentz g p q μ) :
    MemLorentz (f - g) p q μ := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end Sub

section Sum

variable {ε' : Type*} [TopologicalSpace ε'] [ESeminormedAddCommMonoid ε'] [ContinuousAdd ε']
  {ι : Type*}

theorem eLorentzNorm_sum_le {f : ι → α → ε'} {s : Finset ι} (one_le_q : 1 ≤ q) (q_le_p : q ≤ p) :
    eLorentzNorm (∑ i ∈ s, f i) p q μ ≤ ∑ i ∈ s, eLorentzNorm (f i) p q μ := by
  apply Finset.le_sum_of_subadditive (fun f : α → ε' ↦ eLorentzNorm f p q μ)
    eLorentzNorm_zero.le (fun f g ↦ eLorentzNorm_add_le one_le_q q_le_p)

theorem memLorentz_finsetSum (s : Finset ι) {f : ι → α → ε'}
    (hf : ∀ i ∈ s, MemLorentz (f i) p q μ) :
    MemLorentz (fun a ↦ ∑ i ∈ s, f i a) p q μ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro i s his ih hf
    simp only [his, Finset.sum_insert, not_false_iff]
    exact (hf i (s.mem_insert_self i)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem memLorentz_finsetSum' (s : Finset ι) {f : ι → α → ε'}
    (hf : ∀ i ∈ s, MemLorentz (f i) p q μ) :
    MemLorentz (∑ i ∈ s, f i) p q μ := by
  convert memLorentz_finsetSum s hf using 1
  ext x
  simp

end Sum

end MeasureTheory
