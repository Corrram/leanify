import GapRealPlaceExtensions.Article

namespace GapRealPlaceExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,v,⟨hv⟩,x,y⟩
  exact map_add (NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv) x y⟩

end GapRealPlaceExtensions.Proofs
