module

public import Carleson.ToMathlib.MeasureTheory.Function.Rearrangement.Basic
public import Carleson.ToMathlib.MeasureTheory.Integral.Layercake

@[expose] public section

noncomputable section

-- Upstreaming status: Needs significant clean-up (refactoring, code style, extracting lemmas etc.)

open scoped NNReal ENNReal

variable {α ε ε' : Type*} {m : MeasurableSpace α}

namespace MeasureTheory


section rearrangement
variable [ENorm ε] [ENorm ε']

/-! # Equimeasurability of a function and its decreasing rearrangement -/

variable {f : α → ε} {g : α → ε'} {μ : Measure α} {x y : ℝ≥0∞}

lemma measure_enorm_mem_eq_volume_rearrangement_mem_of_support_finite' {ε} [TopologicalSpace ε]
  [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) (hf' : μ f.support < ∞) {s : Set ℝ≥0∞}
  (hs : MeasurableSet s) :
    μ {x | ‖f x‖ₑ ∈ s \ {0}} = volume {x | rearrangement f x μ ∈ s \ {0}} := by
  apply MeasurableSpace.induction_on_inter
    (C := fun s hs ↦ μ {x | ‖f x‖ₑ ∈ s \ {0}} = volume {x | ‖rearrangement f x μ‖ₑ ∈ s \ {0}})
    (borel_eq_generateFrom_Ioi ℝ≥0∞) isPiSystem_Ioi _ _ _ _ _ hs
  · simp
  · intro s hs
    rcases hs with ⟨t, ht⟩
    rw [← ht]
    simp only [Set.mem_Ioi, not_lt_zero, not_false_eq_true, Set.sdiff_singleton_eq_self]
    rw [← distribution, ← distribution, distribution_rearrangement]
  · intro s hs h
    calc _
      _ = μ {x | ‖f x‖ₑ ≠ 0} - μ {x | ‖f x‖ₑ ∈ s \ {0}} := by
        rw [← measure_sdiff]
        · congr with x; grind
        · simp
        · exact AEMeasurable.nullMeasurableSet_preimage hf.enorm (by simp_all)
        · rw [← lt_top_iff_ne_top]
          apply hf'.trans_le'
          gcongr
          simp [Function.support]
      _ = volume {x | rearrangement f x μ ≠ 0} - volume {x | rearrangement f x μ ∈ s \ {0}} := by
        congr
        rw [← ENNReal.bot_eq_zero]
        simp_rw [← bot_lt_iff_ne_bot]
        rw [ENNReal.bot_eq_zero, ← distribution, ← distribution_rearrangement]
        rfl
      _ = volume {x | rearrangement f x μ ∈ sᶜ \ {0}} := by
        rw [← measure_sdiff]
        · nth_rw 1 [Set.sdiff_eq]
          rw [Set.compl_ofPred, ← Set.ofPred_and]
          congr with x
          grind
        · simp
        · exact AEMeasurable.nullMeasurableSet_preimage measurable_rearrangement.aemeasurable (by simp_all)
        · rw [← lt_top_iff_ne_top]
          apply hf'.trans_le'
          rw [← distribution_zero_eq_measure_support, ← distribution_rearrangement]
          unfold distribution
          rw [← ENNReal.bot_eq_zero]
          simp_rw [bot_lt_iff_ne_bot]
          rw [ENNReal.bot_eq_zero]
          gcongr
          simp
  · intro S hSd hSm hS
    calc _
      _ = μ (⋃ i, {x | ‖f x‖ₑ ∈ S i \ {0}}) := by
        rw [Set.iUnion_ofPred]
        congr with x
        simp
      _ = ∑' i, μ ({x | ‖f x‖ₑ ∈ S i \ {0}}) := by
        apply measure_iUnion₀
        · intro i j hij
          unfold Function.onFun
          apply Disjoint.aedisjoint
          rw [Set.disjoint_iff]
          intro x
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, enorm_eq_zero, Set.mem_inter_iff,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, imp_false, not_and, not_not, and_imp]
          intro hi _ hj
          exfalso
          have := hSd hij
          contrapose this
          rw [Set.not_disjoint_iff]
          use ‖f x‖ₑ, hi, hj
        · exact fun i ↦ AEMeasurable.nullMeasurableSet_preimage hf.enorm (by simp_all)
      _ = ∑' i,  volume {x | rearrangement f x μ ∈ S i \ {0}} := by
        congr with i
        exact hS i
      _ = volume (⋃ i, {x | rearrangement f x μ ∈ S i \ {0}}) := by
        symm
        apply measure_iUnion₀
        · intro i j hij
          unfold Function.onFun
          apply Disjoint.aedisjoint
          rw [Set.disjoint_iff]
          intro x
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, imp_false, not_and, not_not, and_imp]
          intro hi _ hj
          exfalso
          have := hSd hij
          contrapose this
          rw [Set.not_disjoint_iff]
          use ‖rearrangement f x μ‖ₑ, hi, hj
        · exact fun i ↦ AEMeasurable.nullMeasurableSet_preimage measurable_rearrangement.aemeasurable (by aesop)
      _ = volume {x | rearrangement f x μ ∈ (⋃ i, S i) \ {0}} := by
        rw [Set.iUnion_ofPred]
        congr with x
        simp

lemma measure_enorm_mem_eq_volume_rearrangement_mem_of_measure_support_lt_top {ε} [TopologicalSpace ε]
  [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) (hf' : μ f.support < ∞) {s : Set ℝ≥0∞}
  (hs : MeasurableSet s) (zero_notin_s : 0 ∉ s) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} := by
  have : s = s \ {0} := by simp_all
  rw [this]
  exact measure_enorm_mem_eq_volume_rearrangement_mem_of_support_finite' hf hf' hs

lemma measure_enorm_mem_eq_volume_rearrangement_mem_of_subset_Ioi {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) {s : Set ℝ≥0∞}
  (hs : MeasurableSet s) (zero_notin_s : 0 ∉ s) (h : ∃ T, (∀ t ∈ s, T < t) ∧ distribution f T μ < ∞) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} := by
  rcases h with ⟨T, hT, hT'⟩
  have hμ : {x | ‖f x‖ₑ ∈ s} = {x | ‖{y | T < ‖f y‖ₑ}.indicator f x‖ₑ ∈ s} := by
    ext x
    unfold Set.indicator
    aesop
  have hvolume : {x | rearrangement f x μ ∈ s}
      = {x | {y | T < ‖rearrangement f y μ‖ₑ}.indicator (rearrangement f · μ) x ∈ s} := by
    ext x
    unfold Set.indicator
    aesop
  rw [hμ, hvolume]
  rw [measure_enorm_mem_eq_volume_rearrangement_mem_of_measure_support_lt_top (μ := μ) _ _ hs zero_notin_s]
  · congr with x
    rw [rearrangement_indicator_setOf_lt_enorm]
  · exact hf.indicator₀ (nullMeasurableSet_lt_enorm hf)
  · rw [← distribution_zero_eq_measure_support, distribution_indicator_setOf_lt_enorm]
    exact min_lt_of_left_lt hT'

lemma measure_enorm_mem_eq_volume_rearrangement_mem {ε} [TopologicalSpace ε] [ENormedAddMonoid ε]
  {f : α → ε} (hf : AEStronglyMeasurable f μ) {s : Set ℝ≥0∞}
  (hs : MeasurableSet s) (zero_notin_s : 0 ∉ s) (inf_not_mem : sInf s ∉ s)
  (hs' : ∀ t ∈ s, distribution f t μ < ∞) :
    μ {x | ‖f x‖ₑ ∈ s} = volume {x | rearrangement f x μ ∈ s} := by
  by_cases s_nonempty : s = ∅
  · rw [s_nonempty]
    simp
  simp_rw [← Set.nonempty_iff_ne_empty] at s_nonempty
  have s_bddBelow : BddBelow s := by simp
  rcases exists_seq_tendsto_sInf s_nonempty s_bddBelow with ⟨u, antitone_u, tendsto_u, hus⟩
  have hμ : {x | ‖f x‖ₑ ∈ s} = ⋃ n, {x | ‖{y | u n < ‖f y‖ₑ}.indicator f x‖ₑ ∈ s} := by
    ext x
    unfold Set.indicator
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hfs
      have : ∃ i, u i < ‖f x‖ₑ := by
        refine iInf_lt_iff.mp ?_
        rw [iInf_eq_of_tendsto antitone_u tendsto_u]
        apply lt_of_le_of_ne (sInf_le hfs)
        grind
      rcases this with ⟨i, hi⟩
      use i
      split_ifs
      use hfs
    · aesop
  have hvolume : {x | rearrangement f x μ ∈ s}
      = ⋃ n, {x | {y | u n < ‖rearrangement f y μ‖ₑ}.indicator (rearrangement f · μ) x ∈ s} := by
    ext x
    unfold Set.indicator
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hfs
      have : ∃ i, u i < rearrangement f x μ := by
        refine iInf_lt_iff.mp ?_
        rw [iInf_eq_of_tendsto antitone_u tendsto_u]
        apply lt_of_le_of_ne (sInf_le hfs)
        grind
      rcases this with ⟨i, hi⟩
      use i
      simp only [enorm_eq_self]
      split_ifs
      use hfs
    · aesop
  rw [hμ, hvolume, Monotone.measure_iUnion, Monotone.measure_iUnion]
  · congr with i
    rw [measure_enorm_mem_eq_volume_rearrangement_mem_of_measure_support_lt_top (μ := μ) _ _ hs zero_notin_s]
    · congr with x
      rw [rearrangement_indicator_setOf_lt_enorm]
    · exact hf.indicator₀ (nullMeasurableSet_lt_enorm hf)
    · rw [← distribution_zero_eq_measure_support, distribution_indicator_setOf_lt_enorm]
      exact min_lt_of_left_lt (hs' (u i) (hus i))
  · intro n m hmn
    simp only
    unfold Set.indicator
    intro x
    simp only [Set.mem_ofPred_eq]
    split_ifs with hn hm
    · exact id
    · exfalso
      simp only [enorm_eq_self, not_lt] at hn hm
      have := antitone_u hmn
      order
    · simp [zero_notin_s]
    · exact id
  · intro n m hmn
    simp only
    unfold Set.indicator
    intro x
    simp only [Set.mem_ofPred_eq]
    split_ifs with hn hm
    · exact id
    · exfalso
      simp only [not_lt] at hn hm
      have := antitone_u hmn
      order
    · simp [zero_notin_s]
    · exact id

lemma distribution_comp_eq_distribution_comp_rearrangement_of_le {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (g_zero : g 0 = 0)
  {t : ℝ≥0∞} (h : ∃ T, (∀ s ≤ T, g s ≤ t) ∧ distribution f T μ < ∞) :
    distribution (fun x ↦ g ‖f x‖ₑ) t μ = distribution (g ∘ (rearrangement f · μ)) t volume := by
  unfold distribution
  simp only [enorm_eq_self]
  calc _
    _ = μ {x | ‖f x‖ₑ ∈ g ⁻¹' Set.Ioi t} := by rfl
    _ = volume {s | rearrangement f s μ ∈ g ⁻¹' Set.Ioi t} := by
      apply measure_enorm_mem_eq_volume_rearrangement_mem_of_subset_Ioi hf (by measurability) (by aesop)
      rcases h with ⟨T, hT, hT'⟩
      use T
      simp only [Set.mem_preimage, Set.mem_Ioi, hT', and_true]
      intro s hs
      contrapose! hs
      exact hT s hs

lemma distribution_comp_eq_distribution_comp_rearrangement {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) (hf' : ∀ σ > 0, distribution f σ μ < ∞) {g : ℝ≥0∞ → ℝ≥0∞} {t : ℝ≥0∞}
  (hg : Measurable g) (g_zero : g 0 = 0) :
    distribution (fun x ↦ g ‖f x‖ₑ) t μ = distribution (g ∘ (rearrangement f · μ)) t volume := by
  by_cases! h : sInf (g ⁻¹' Set.Ioi t) ≠ 0
  · rw [← ENNReal.bot_eq_zero, ← bot_lt_iff_ne_bot, ENNReal.bot_eq_zero] at h
    apply distribution_comp_eq_distribution_comp_rearrangement_of_le hf hg g_zero
    rcases exists_between h with ⟨T, hT, hT'⟩
    use T
    simp only [hf' _ hT, and_true]
    intro s hs
    by_contra!
    have : sInf (g ⁻¹' Set.Ioi t) ≤ s := by
      apply sInf_le
      exact this
    order
  unfold distribution
  simp only [enorm_eq_self]
  calc _
    _ = μ {x | ‖f x‖ₑ ∈ g ⁻¹' Set.Ioi t} := by rfl
    _ = volume {s | rearrangement f s μ ∈ g ⁻¹' Set.Ioi t} := by
      apply measure_enorm_mem_eq_volume_rearrangement_mem hf (by measurability) (by aesop)
      · rw [h]
        aesop
      intro σ hσ
      apply hf'
      contrapose! hσ
      aesop

lemma lintegral_comp_rearrangement {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (g_zero : g 0 = 0)
  (hg' : ∀ t > 0, distribution f t μ = ∞ → ∃ S > 0, ∀ y > t, S < g y) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) := by
  set T := sInf {σ | distribution f σ μ < ∞}
  rw [lintegral_eq_lintegral_distribution _ (by fun_prop)]
  symm
  rw [lintegral_eq_lintegral_distribution _ (by fun_prop)]
  symm
  by_cases hT : T = 0
  · congr with t
    apply distribution_comp_eq_distribution_comp_rearrangement hf _ hg g_zero
    unfold T at hT
    rw [← ENNReal.bot_eq_zero, sInf_eq_bot] at hT
    intro σ hσ
    rcases hT σ hσ with ⟨s, hs, hsσ⟩
    exact hs.trans_le' (distribution_mono_right hsσ.le)
  unfold T at hT
  rw [← ENNReal.bot_eq_zero, sInf_eq_bot] at hT
  simp only [bot_eq_zero', Set.mem_ofPred_eq, not_forall, not_exists,
    not_and, not_lt] at hT
  simp_rw [← not_lt, imp_not_comm, not_lt, top_le_iff] at hT
  rcases hT with ⟨u, u_pos, hu⟩
  rcases exists_between u_pos with ⟨t, t_pos, ht⟩
  have ht := hu t ht
  have hS : ∃ S > 0, distribution (fun x ↦ g ‖f x‖ₑ) S μ = ∞ := by
    rcases hg' t t_pos ht with ⟨S, S_pos, hS⟩
    use S, S_pos
    rw [← top_le_iff, ← ht]
    unfold distribution
    gcongr 2 with x
    intro h
    simp only [enorm_eq_self]
    exact hS _ h
  have hS' : ∃ S > 0, distribution (fun t ↦ g (rearrangement f t μ)) S volume = ∞ := by
    rcases hg' t t_pos ht with ⟨S, S_pos, hS⟩
    use S, S_pos
    rw [← top_le_iff, ← ht, ← distribution_rearrangement]
    unfold distribution
    gcongr 2 with x
    intro h
    simp only [enorm_eq_self]
    exact hS _ h
  convert (Eq.refl ∞)
  · rw [eq_top_iff]
    rcases hS with ⟨S, S_pos, hS⟩
    calc _
      _ = ∫⁻ t in Set.Iio S, ⊤ := by
        rw [lintegral_const]
        simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter]
        rw [ENNReal.volume_Iio, ENNReal.top_mul S_pos.ne']
      _ = ∫⁻ t in Set.Iio S, distribution (fun x ↦ g ‖f x‖ₑ) t μ := by
        apply setLIntegral_congr_fun measurableSet_Iio
        intro x hx
        simp only
        symm
        rw [eq_top_iff, ← hS]
        apply distribution_mono_right hx.le
      _ ≤ ∫⁻ t, distribution (fun x ↦ g ‖f x‖ₑ) t μ := by
        apply setLIntegral_le_lintegral
  · rw [eq_top_iff]
    rcases hS' with ⟨S, S_pos, hS⟩
    calc _
      _ = ∫⁻ t in Set.Iio S, ⊤ := by
        rw [lintegral_const]
        simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter]
        rw [ENNReal.volume_Iio, ENNReal.top_mul S_pos.ne']
      _ = ∫⁻ t in Set.Iio S, distribution (fun t ↦ g (rearrangement f t μ)) t volume := by
        apply setLIntegral_congr_fun measurableSet_Iio
        intro x hx
        simp only
        symm
        rw [eq_top_iff, ← hS]
        apply distribution_mono_right hx.le
      _ ≤ ∫⁻ t, distribution (fun t ↦ g (rearrangement f t μ)) t volume := by
        apply setLIntegral_le_lintegral

lemma lintegral_comp_rearrangement_of_distribution_ne_top {ε} [TopologicalSpace ε]
  [ENormedAddMonoid ε] {f : α → ε} (hf : AEStronglyMeasurable f μ)
  (hf' : ∀ t > 0, distribution f t μ ≠ ⊤) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (g_zero : g 0 = 0) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) := by
  apply lintegral_comp_rearrangement hf hg g_zero
  intro t t_pos h
  exfalso
  exact hf' t t_pos h

lemma lintegral_comp_rearrangement_of_exists_lt {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (g_zero : g 0 = 0)
  (hg' : ∀ t > 0, ∃ S > 0, ∀ y > t, S < g y) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) := by
  apply lintegral_comp_rearrangement hf hg g_zero
  intro t t_pos _
  exact hg' t t_pos

lemma lintegral_comp_rearrangement_of_strictMono {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) (g_zero : g 0 = 0)
  (hg' : StrictMono g) :
    ∫⁻ x, g ‖f x‖ₑ ∂μ = ∫⁻ t, g (rearrangement f t μ) := by
  apply lintegral_comp_rearrangement_of_exists_lt hf hg g_zero
  intro t t_pos
  use g t
  rw [← g_zero]
  use hg' t_pos, fun y hy ↦ hg' hy

--TODO: more versions with more general assumptions on g

-- Lemma 1.1.22 of [Ian Tice]
lemma lintegral_rearrangement_pow {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ t, (rearrangement f t μ) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  symm
  apply lintegral_comp_rearrangement_of_strictMono (g := fun t ↦ t ^ p) hf (by fun_prop) (by simpa)
  exact ENNReal.strictMono_rpow_of_pos hp

lemma lintegral_rearrangement {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) :
    ∫⁻ t, (rearrangement f t μ) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  have := lintegral_rearrangement_pow hf zero_lt_one
  simp at this
  assumption

lemma eLpNorm'_rearrangement {ε} [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε}
  (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm' (rearrangement f · μ) p volume = eLpNorm' f p μ := by
  unfold eLpNorm'
  simp only [enorm_eq_self, one_div]
  rw [lintegral_rearrangement_pow hf hp]

end rearrangement

end MeasureTheory
