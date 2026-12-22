import GapConeParameterSets.Article

namespace GapConeParameterSets.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩⟩
  exact NumberField.mixedEmbedding.fundamentalCone.measurableSet_paramSet R⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩⟩
  exact NumberField.mixedEmbedding.fundamentalCone.isCompact_compactSet R⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,x,hx⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (K := R)).left_inv hx⟩

end GapConeParameterSets.Proofs
