import GapMixedEmbeddingSums.Article

namespace GapMixedEmbeddingSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x,y⟩
  exact map_add (NumberField.mixedEmbedding.commMap R) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x,y⟩
  exact map_add (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K := R)) x y⟩

end GapMixedEmbeddingSums.Proofs
