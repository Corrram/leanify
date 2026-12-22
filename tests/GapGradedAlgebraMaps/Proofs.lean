import GapGradedAlgebraMaps.Article

namespace GapGradedAlgebraMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ d h
  exact h⟩

end GapGradedAlgebraMaps.Proofs
