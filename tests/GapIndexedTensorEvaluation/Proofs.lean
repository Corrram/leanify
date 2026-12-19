import GapIndexedTensorEvaluation.Article

namespace GapIndexedTensorEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,t,x⟩
  exact PiTensorProduct.constantBaseRingEquiv_tprod x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,I,f,⟨h⟩,⟨k⟩,x⟩
  change PiTensorProduct.lift f (PiTensorProduct.tprod R x) = _
  simp⟩

end GapIndexedTensorEvaluation.Proofs
