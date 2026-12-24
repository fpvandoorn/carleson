module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Continuity

@[expose] public section

noncomputable section

-- Upstreaming status: Needs significant clean-up (refactoring, code style, extracting lemmas etc.)

open scoped NNReal ENNReal

variable {α ε ε' : Type*} {m : MeasurableSpace α}

namespace MeasureTheory


section rearrangement
variable [ENorm ε] [ENorm ε']

/-! # Decreasing rearrangements `f^#` -/
/- many lemma statements were initially taken from
https://github.com/fpvandoorn/BonnAnalysis/blob/master/BonnAnalysis/LorentzSpace.lean -/

/-- The decreasing rearrangement function `f^#`. It equals `μ univ` for `t = 0`.
Note that unlike the notes, we also define this for `t = ∞`. -/
def rearrangement (f : α → ε) (t : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  sInf {σ | distribution f σ μ ≤ t}


variable {f : α → ε} {g : α → ε'} {μ : Measure α} {x y : ℝ≥0∞}

@[simp] lemma rearrangement_top : rearrangement f ⊤ μ = 0 := by
  unfold rearrangement
  simp

@[gcongr] lemma rearrangement_mono_right (h : x ≤ y) :
    rearrangement f y μ ≤ rearrangement f x μ := by
  apply sInf_le_sInf
  intro σ hσ
  exact hσ.out.trans h

lemma antitone_rearrangement : (Antitone (fun t ↦ rearrangement f t μ)) :=
  fun _ _ h ↦ rearrangement_mono_right h

@[fun_prop]
lemma measurable_rearrangement : Measurable (fun t ↦ rearrangement f t μ) :=
  Antitone.measurable (antitone_rearrangement (f := f) (μ := μ))

@[fun_prop]
lemma _root_.Measurable.rearrangement {α' : Type*} {m : MeasurableSpace α'} {g : α' → ℝ≥0∞}
  (hg : Measurable g) :
    Measurable (fun y : α' ↦ rearrangement f (g y) μ) := by fun_prop

lemma rearrangement_distribution_le : rearrangement f (distribution f x μ) μ ≤ x :=
  sInf_le (by simp)

lemma distribution_rearrangement_le : distribution f (rearrangement f x μ) μ ≤ x := by
  by_cases hx : rearrangement f x μ = ⊤;
  · aesop
  · -- By definition of `rearrangement`, we know that for any ε > 0, `distribution f (rearrangement f x μ + ε) μ ≤ x`.
    have h_eps : ∀ ε > 0, distribution f (rearrangement f x μ + ε) μ ≤ x := by
      intro ε ε_pos
      have := exists_lt_of_csInf_lt (by contrapose! hx; simp_all [rearrangement]) (ENNReal.lt_add_right hx ε_pos.ne')
      rcases this with  ⟨σ, hσ₁, hσ₂⟩
      exact le_trans (distribution_mono_right hσ₂.le) hσ₁;
    have h_lim : Filter.Tendsto (fun ε => distribution f (rearrangement f x μ + ε) μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (distribution f (rearrangement f x μ) μ)) := by
      have h_lim : ContinuousWithinAt (fun ε => distribution f (rearrangement f x μ + ε) μ) (Set.Ioi 0) 0 := by
        have h_lim : ContinuousWithinAt (fun ε => distribution f ε μ) (Set.Ioi (rearrangement f x μ)) (rearrangement f x μ) :=
          continuousWithinAt_distribution (rearrangement f x μ);
        rw [ContinuousWithinAt] at *;
        convert! h_lim.comp (show Filter.Tendsto (fun ε : ℝ≥0∞ => rearrangement f x μ + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin (rearrangement f x μ) (Set.Ioi (MeasureTheory.rearrangement f x μ))) from ?_) using 2;
        · rw [ add_zero ];
        · rw [ tendsto_nhdsWithin_iff ];
          simp_all only [gt_iff_lt, Set.mem_Ioi]
          constructor
          · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by continuity) _ _ (by simp));
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using ENNReal.lt_add_right hx hn.ne';
      simpa using h_lim.tendsto
    exact le_of_tendsto h_lim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h_eps ε hε)

-- Lemma 1.1.22 of [Ian Tice]
lemma lt_rearrangement_iff_lt_distribution {f : α → ε} {μ : Measure α} {t : ℝ≥0∞} {y : ℝ≥0∞} :
    y < rearrangement f t μ ↔ t < distribution f y μ := by
  constructor
  · unfold rearrangement
    intro h
    contrapose! h
    apply sInf_le
    simpa
  · intro h
    contrapose! h
    calc _
      _ ≤ distribution f (rearrangement f t μ) μ := distribution_mono_right h
      _ ≤ t := distribution_rearrangement_le

lemma rearrangement_le_iff_distribution_le {f : α → ε} {μ : Measure α} {t : ℝ≥0∞} {y : ℝ≥0∞} :
    rearrangement f t μ ≤ y ↔ distribution f y μ ≤ t := by
  contrapose!
  apply lt_rearrangement_iff_lt_distribution

end rearrangement

end MeasureTheory
