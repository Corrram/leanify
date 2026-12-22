import GapIntegralFieldMaps.Article

namespace GapIntegralFieldMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,f,x⟩
  exact (NumberField.RingOfIntegers.mapRingEquiv f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,f,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x0
  exact (Rat.ringOfIntegersEquiv).symm_apply_apply x0⟩

end GapIntegralFieldMaps.Proofs
