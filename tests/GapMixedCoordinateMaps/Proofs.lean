import GapMixedCoordinateMaps.Article

namespace GapMixedCoordinateMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.mixedSpaceToRealMixedSpace R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.euclidean.toMixed R).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.indexEquiv R).apply_symm_apply x⟩

end GapMixedCoordinateMaps.Proofs
