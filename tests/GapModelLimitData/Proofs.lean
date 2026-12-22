import GapModelLimitData.Article

namespace GapModelLimitData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  rfl⟩

end GapModelLimitData.Proofs
