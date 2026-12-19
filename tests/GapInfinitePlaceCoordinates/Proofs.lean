import GapInfinitePlaceCoordinates.Article

namespace GapInfinitePlaceCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,v,x⟩
  exact (NumberField.InfinitePlace.Completion.equivCompletion v).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,v,x⟩
  exact (NumberField.InfinitePlace.Completion.equiv v).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,v,x⟩
  exact (NumberField.InfinitePlace.Completion.isometryEquivCompletion v).symm_apply_apply x⟩

end GapInfinitePlaceCoordinates.Proofs
