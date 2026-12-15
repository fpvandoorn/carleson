module

public import Mathlib.MeasureTheory.Function.EssSup

@[expose] public section

/-! # Additions to `Mathlib.MeasureTheory.Function.EssSup`

Upstreaming status: ready.
-/

open Filter

namespace MeasureTheory

variable {α β : Type*} {m : MeasurableSpace α} {μ : Measure α}
  [ConditionallyCompleteLinearOrder β] [TopologicalSpace β] [FirstCountableTopology β]
  [OrderTopology β] {f : α → β} {c : β}

theorem essSup_le_iff (hf : IsBoundedUnder (· ≤ ·) (ae μ) f := by isBoundedDefault)
    (hf' : IsCoboundedUnder (· ≤ ·) (ae μ) f := by isBoundedDefault) :
    essSup f μ ≤ c ↔ ∀ᵐ x ∂μ, f x ≤ c :=
  ⟨fun h ↦ (ae_le_essSup hf).mono fun _ hx ↦ hx.trans h, fun h ↦ essSup_le_of_ae_le c h hf'⟩

end MeasureTheory
