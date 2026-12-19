import GapEmbeddingBasisCoordinates.Article

namespace GapEmbeddingBasisCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.canonicalEmbedding.latticeBasis R).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.mixedEmbedding.stdBasis R).repr).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.mixedEmbedding.latticeBasis R).repr).symm_apply_apply x⟩

end GapEmbeddingBasisCoordinates.Proofs
