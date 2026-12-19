import GapAdicRingCoordinates.Article

namespace GapAdicRingCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,x,n⟩
  exact AdicCompletion.evalₐ_of I n x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,⟨h⟩,x⟩
  exact (AdicCompletion.ofLinearEquiv I R).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,I,f,x⟩
  exact (AdicCompletion.congr I f).symm_apply_apply x⟩

end GapAdicRingCoordinates.Proofs
