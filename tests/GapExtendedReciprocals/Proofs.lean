import GapExtendedReciprocals.Article

namespace GapExtendedReciprocals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact (EReal.coe_inv x.val).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact abs_pos.mpr x.property⟩

end GapExtendedReciprocals.Proofs
