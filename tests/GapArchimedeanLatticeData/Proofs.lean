import GapArchimedeanLatticeData.Article

namespace GapArchimedeanLatticeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.fundamentalCone.integerSetToAssociates_surjective R x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.fundamentalCone.hasFDerivAt_expMapBasis R x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x⟩
  exact x.property⟩

end GapArchimedeanLatticeData.Proofs
