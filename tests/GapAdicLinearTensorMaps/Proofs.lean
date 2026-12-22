import GapAdicLinearTensorMaps.Article

namespace GapAdicLinearTensorMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,c,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,⟨h⟩,x⟩
  exact (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I R).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,I,n⟩
  exact AdicCompletion.ofPowSMul_injective I (M := R) n⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,f,h,x⟩
  exact AdicCompletion.kerProj_of h.down x⟩

end GapAdicLinearTensorMaps.Proofs
