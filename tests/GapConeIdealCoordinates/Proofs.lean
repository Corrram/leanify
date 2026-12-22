import GapConeIdealCoordinates.Article

namespace GapConeIdealCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,J,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,J,n,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.idealSetEquivNorm R J n).symm_apply_apply x⟩

end GapConeIdealCoordinates.Proofs
