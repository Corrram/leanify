import GapTensorAdjunctions.Article

namespace GapTensorAdjunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, f⟩
  exact (AlgHom.liftEquiv R A A A).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, f⟩
  exact (Algebra.TensorProduct.liftEquivRight R A A A).symm_apply_apply f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, f⟩
  exact (Algebra.TensorProduct.liftEquiv (R := R) (S := R) (A := A) (B := A) (C := A)).symm_apply_apply f⟩

end GapTensorAdjunctions.Proofs
