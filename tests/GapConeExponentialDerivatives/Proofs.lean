import GapConeExponentialDerivatives.Article

namespace GapConeExponentialDerivatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,w,x⟩
  exact NumberField.mixedEmbedding.fundamentalCone.hasDerivAt_expMap_single w x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.fundamentalCone.hasFDerivAt_expMap x⟩

end GapConeExponentialDerivatives.Proofs
