module

public import Mathlib.Data.Set.Lattice.Order

/-!
# Unions and intersections of superlevel sets

For `g : α → β`, the strict superlevel sets `{x | s < g x}` are antitone in `s`. Their union over
`s > t` is `{x | t < g x}` if `β` is densely ordered (`Set.biUnion_gt_setOf_lt`), and their
intersection over `s < t` is `{x | t ≤ g x}` (`Set.biInter_lt_setOf_lt`).
-/

public section

variable {α β : Type*} {g : α → β}

namespace Set

lemma biUnion_gt_setOf_lt [Preorder β] [DenselyOrdered β] (t : β) :
    ⋃ s > t, {x | s < g x} = {x | t < g x} := by
  ext x
  simpa using ⟨fun ⟨_, hts, hs⟩ ↦ hts.trans hs, exists_between⟩

lemma biInter_lt_setOf_lt [LinearOrder β] (t : β) : ⋂ s < t, {x | s < g x} = {x | t ≤ g x} := by
  ext x
  simp [forall_lt_iff_le]

end Set
