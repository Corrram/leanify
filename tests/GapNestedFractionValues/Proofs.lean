import GapNestedFractionValues.Article

namespace GapNestedFractionValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ d a b h
  rw [h.1, h.2]
  rfl⟩

end GapNestedFractionValues.Proofs
