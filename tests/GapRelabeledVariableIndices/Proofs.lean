import GapRelabeledVariableIndices.Article

namespace GapRelabeledVariableIndices.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,n,k,g⟩
  intro i
  rfl⟩

end GapRelabeledVariableIndices.Proofs
