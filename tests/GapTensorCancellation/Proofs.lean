import GapTensorCancellation.Article

namespace GapTensorCancellation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, N, P, Q, e, f⟩
  exact Module.Invertible.leftCancelEquiv_comp_lTensor_comp_symm e f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, N, P, Q, e, f⟩
  exact Module.Invertible.rightCancelEquiv_comp_rTensor_comp_symm e f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, M, N, P, Q, e, f⟩
  exact (Module.Invertible.rTensorEquiv P Q e).symm_apply_apply f⟩

end GapTensorCancellation.Proofs
