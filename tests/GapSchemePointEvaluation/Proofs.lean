import GapSchemePointEvaluation.Article

namespace GapSchemePointEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, U, ⟨x, h⟩, f⟩
  rfl⟩

end GapSchemePointEvaluation.Proofs
