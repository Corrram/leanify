import GapQuotientTensors.Article

namespace GapQuotientTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, I⟩
  exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I).bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, I⟩
  exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, I⟩
  exact (Algebra.TensorProduct.tensorQuotientEquiv (R := R) R A A I).bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, A, h, I⟩
  exact (Algebra.TensorProduct.quotientTensorEquiv (R := R) R A A I).bijective⟩

end GapQuotientTensors.Proofs
