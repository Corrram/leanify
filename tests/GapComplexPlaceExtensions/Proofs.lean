import GapComplexPlaceExtensions.Article

namespace GapComplexPlaceExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,v,x,y⟩
  exact map_add (NumberField.InfinitePlace.Completion.extensionEmbedding v) x y⟩

end GapComplexPlaceExtensions.Proofs
