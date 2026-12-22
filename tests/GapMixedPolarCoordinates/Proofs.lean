import GapMixedPolarCoordinates.Article

namespace GapMixedPolarCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x,hx⟩
  exact (NumberField.mixedEmbedding.polarCoord R).left_inv hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x,hx⟩
  exact (NumberField.mixedEmbedding.polarCoordReal R).left_inv hx⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x,hx⟩
  exact (NumberField.mixedEmbedding.polarSpaceCoord R).left_inv hx⟩

end GapMixedPolarCoordinates.Proofs
