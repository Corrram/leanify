import GapMixedNormCoordinates.Article

namespace GapMixedNormCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x,w⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x,w⟩
  exact NumberField.mixedEmbedding.normAtComplexPlaces_apply_isComplex w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x,w⟩
  exact NumberField.mixedEmbedding.negAt_signSet_apply_isReal x w⟩

end GapMixedNormCoordinates.Proofs
