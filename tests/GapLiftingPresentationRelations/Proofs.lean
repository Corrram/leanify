import GapLiftingPresentationRelations.Article

namespace GapLiftingPresentationRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  rfl⟩

end GapLiftingPresentationRelations.Proofs
