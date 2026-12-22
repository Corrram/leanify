import GapPolarDifferentials.Article

namespace GapPolarDifferentials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.mixedEmbedding.measurableEquivRealMixedSpacePolarSpace R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.hasFDerivAt_polarCoordReal_symm R x⟩

end GapPolarDifferentials.Proofs
