import GapConeBasisCoordinates.Article

namespace GapConeBasisCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.mixedEmbedding.fundamentalCone.completeBasis R).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.equivFinRank (K := R)).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,w⟩
  change NumberField.mixedEmbedding.fundamentalCone.completeBasis R w = NumberField.mixedEmbedding.fundamentalCone.completeFamily R w
  rw [NumberField.mixedEmbedding.fundamentalCone.completeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨a⟩,x,y⟩
  exact map_add (NumberField.mixedEmbedding.fundamentalCone.realSpaceToLogSpace (K := R)) x y⟩

end GapConeBasisCoordinates.Proofs
