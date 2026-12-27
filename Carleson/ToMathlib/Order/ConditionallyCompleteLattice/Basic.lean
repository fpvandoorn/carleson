module

public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

public section

-- Upstreaming status: ready

-- Equality counterpart of ciSup_mono_of_forall_exists:
-- https://github.com/leanprover-community/mathlib4/blob/3b6ff0bc4f55f495fb9abe1e09162a3be7bed6d4/Mathlib/Order/ConditionallyCompleteLattice/Indexed.lean#L144-L146
--currently unused
theorem ciSup_eq_ciSup {α : Type*} {ι ι' : Sort*} [ConditionallyCompleteLinearOrder α]
  {f : ι → α} {g : ι' → α} (h₀ : ∀ i, ∃ j, f i ≤ g j) (h₁ : ∀ j, ∃ i, g j ≤ f i) :
    ⨆ i, f i = ⨆ j, g j :=
  csSup_eq_csSup_of_forall_exists_le (by simpa using h₀) (by simpa using h₁)

@[simp]
theorem WithTop.iSup_coe_eq_top' {α : Type*} [ConditionallyCompleteLinearOrderBot α] [NoTopOrder α] :
  ⨆ (i : α), ↑i = (⊤ : WithTop α) := by
  rw [WithTop.iSup_coe_eq_top]
  simp
