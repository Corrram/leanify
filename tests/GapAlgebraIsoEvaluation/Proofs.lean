import GapAlgebraIsoEvaluation.Article

namespace GapAlgebraIsoEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  rfl⟩

end GapAlgebraIsoEvaluation.Proofs
