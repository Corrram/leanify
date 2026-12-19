import GapTrivialMonoidBialgebras.Article

namespace GapTrivialMonoidBialgebras.Proofs
open Leanify.Types TensorProduct

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,M,m,h,x⟩
  let := m
  have := h.down
  exact (MonoidAlgebra.bialgEquivOfSubsingleton (R := R) M).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,M,m,h,x⟩
  let := m
  have := h.down
  exact (AddMonoidAlgebra.bialgEquivOfSubsingleton (R := R) M).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,M,m,x⟩
  let := m
  exact (MonoidAlgebra.toAdditiveBialgEquiv R R M).symm_apply_apply x⟩

end GapTrivialMonoidBialgebras.Proofs
