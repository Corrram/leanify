import GapFractionalBasisCoordinates.Article

namespace GapFractionalBasisCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,I,x⟩
  exact ((NumberField.fractionalIdealBasis R I).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,I,x⟩
  exact ((NumberField.basisOfFractionalIdeal R I).repr).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,I,x⟩
  exact ((NumberField.mixedEmbedding.fractionalIdealLatticeBasis R I).repr).symm_apply_apply x⟩

end GapFractionalBasisCoordinates.Proofs
