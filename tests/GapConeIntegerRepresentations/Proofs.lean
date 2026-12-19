import GapConeIntegerRepresentations.Article

namespace GapConeIntegerRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.integerSetEquiv R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,n,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.integerSetEquivNorm R n).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,J,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.idealSetEquiv R J).symm_apply_apply x⟩

end GapConeIntegerRepresentations.Proofs
