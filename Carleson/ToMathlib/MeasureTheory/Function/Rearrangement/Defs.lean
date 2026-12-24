module

public import Carleson.ToMathlib.MeasureTheory.Function.Distribution.Continuity

/-!
# The decreasing rearrangement

The decreasing rearrangement `f^*` of a function `f : α → ε` with respect to a measure `μ` is
`rearrangement f t μ = sInf {σ | distribution f σ μ ≤ t}`, the generalised inverse of the
distribution function. It is a function `ℝ≥0∞ → ℝ≥0∞`, characterised by
`rearrangement f t μ ≤ y ↔ distribution f y μ ≤ t`.

## Main definitions

* `MeasureTheory.rearrangement f t μ`: the decreasing rearrangement `f^*` of `f`.

## Main results

* `MeasureTheory.rearrangement_le_iff_distribution_le`,
  `MeasureTheory.lt_rearrangement_iff_lt_distribution`: the relation with the distribution function.
* `MeasureTheory.antitone_rearrangement`, `MeasureTheory.measurable_rearrangement`: the
  rearrangement is antitone, hence measurable.

Further properties are in `Rearrangement.Basic`. Equimeasurability of `‖f‖ₑ` and `f^*` and its
consequences for integrals are in `Rearrangement.Equimeasurable`, integrals of `f^*` over `[0, t)`
are in `Rearrangement.SetLIntegral`.

## References

* Many statements were initially taken from
  https://github.com/fpvandoorn/BonnAnalysis/blob/master/BonnAnalysis/LorentzSpace.lean
-/

-- Upstreaming status: should go to mathlib after `distribution`.

@[expose] public section

noncomputable section

open ENNReal

namespace MeasureTheory

variable {α β ε : Type*} {m : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {x y t : ℝ≥0∞} [ENorm ε] {f : α → ε}

/-- The decreasing rearrangement `f^*` of `f`: `rearrangement f t μ` is the smallest threshold `σ`
with `distribution f σ μ ≤ t`. It is defined for all `t : ℝ≥0∞`, with `rearrangement f ∞ μ = 0`;
at `t = 0` it is the essential supremum of `‖f‖ₑ` (`rearrangement_zero_eq_eLpNormEssSup`). -/
def rearrangement (f : α → ε) (t : ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  sInf {σ | distribution f σ μ ≤ t}

/-! ### Relation with the distribution function -/

lemma distribution_rearrangement_le : distribution f (rearrangement f x μ) μ ≤ x := by
  rw [rearrangement, distribution_sInf]
  exact iSup₂_le fun _ h ↦ h

lemma rearrangement_le_iff_distribution_le :
    rearrangement f t μ ≤ y ↔ distribution f y μ ≤ t :=
  ⟨fun h ↦ (distribution_mono_right h).trans distribution_rearrangement_le, fun h ↦ sInf_le h⟩

-- Lemma 1.1.22 of [Ian Tice]
lemma lt_rearrangement_iff_lt_distribution :
    y < rearrangement f t μ ↔ t < distribution f y μ := by
  simpa only [not_le] using rearrangement_le_iff_distribution_le.not

lemma rearrangement_distribution_le : rearrangement f (distribution f x μ) μ ≤ x :=
  rearrangement_le_iff_distribution_le.mpr le_rfl

/-! ### Monotonicity and measurability in the threshold -/

@[gcongr] lemma rearrangement_mono_right (h : x ≤ y) :
    rearrangement f y μ ≤ rearrangement f x μ :=
  rearrangement_le_iff_distribution_le.mpr (distribution_rearrangement_le.trans h)

lemma antitone_rearrangement : Antitone (fun t ↦ rearrangement f t μ) :=
  fun _ _ h ↦ rearrangement_mono_right h

@[simp] lemma rearrangement_top : rearrangement f ⊤ μ = 0 :=
  nonpos_iff_eq_zero.mp (rearrangement_le_iff_distribution_le.mpr le_top)

@[fun_prop]
lemma measurable_rearrangement : Measurable (fun t ↦ rearrangement f t μ) :=
  antitone_rearrangement.measurable

@[fun_prop]
lemma _root_.Measurable.rearrangement {g : β → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun y : β ↦ rearrangement f (g y) μ) := by
  fun_prop

end MeasureTheory
