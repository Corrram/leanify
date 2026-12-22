import GapScalarBasis.Article

namespace GapScalarBasis.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, M, I, b, i⟩
  exact Algebra.TensorProduct.basis_apply (A := A) b i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, x⟩
  exact Algebra.TensorProduct.includeLeftSubRight_algebraMap_zero (S := A) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, n⟩
  exact (Algebra.TensorProduct.piScalarRight R R A (Fin n)).bijective⟩

end GapScalarBasis.Proofs
