import GapCoefficientReconstructions.Article

namespace GapCoefficientReconstructions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, x⟩
  exact PolyEquivTensor.right_inv R A x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, x⟩
  exact PolyEquivTensor.right_inv R A x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, n, x⟩
  exact MatrixEquivTensor.right_inv (Fin n) R A x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, A, h, n, x⟩
  exact MatrixEquivTensor.right_inv (Fin n) R A x⟩

end GapCoefficientReconstructions.Proofs
