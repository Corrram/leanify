import GapFreeRingVariableMaps.Article

namespace GapFreeRingVariableMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,x⟩
  exact (freeCommRingEquivMvPolynomialInt A).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,⟨h⟩,x⟩
  exact (FreeRing.subsingletonEquivFreeCommRing A).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,f,x⟩
  exact FreeCommRing.map_of f x⟩

end GapFreeRingVariableMaps.Proofs
