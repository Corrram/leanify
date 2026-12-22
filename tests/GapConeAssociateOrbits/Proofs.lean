import GapConeAssociateOrbits.Article

namespace GapConeAssociateOrbits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.integerSetQuotEquivAssociates R).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.fundamentalCone.quotIntNorm_apply x⟩

end GapConeAssociateOrbits.Proofs
