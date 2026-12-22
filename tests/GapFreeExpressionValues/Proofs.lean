import GapFreeExpressionValues.Article

namespace GapFreeExpressionValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

end GapFreeExpressionValues.Proofs
