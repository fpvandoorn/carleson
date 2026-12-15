module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

@[expose] public section

/-! # Additions to `Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable`

Upstreaming status: mathlib does not tag `AEStronglyMeasurable.comp_measurable` with `fun_prop`.
Without the attribute, `fun_prop` fails on goals such as
`AEStronglyMeasurable (fun t : ℝ≥0 ↦ t * distribution f t μ ^ r) ν`
(used in `LorentzSeminorm/Defs.lean`); there, `Measurable.aestronglyMeasurable (by fun_prop)` works
instead. Decide when upstreaming whether to propose the attribute or to use explicit proofs.
-/

namespace MeasureTheory

attribute [fun_prop] AEStronglyMeasurable.comp_measurable

end MeasureTheory
