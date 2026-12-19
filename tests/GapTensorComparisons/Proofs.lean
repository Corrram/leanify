import GapTensorComparisons.Article

namespace GapTensorComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, B, C, U, V, f, g, ⟨p⟩, ⟨q⟩, a, b, c⟩
  apply IsTensorProduct.assocOfMapSMul_tmul⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, B, S, a, b, c, s, ⟨t⟩, e, x⟩
  exact (Algebra.tensorQuotientTensorEquiv B e).symm_apply_apply x⟩

end GapTensorComparisons.Proofs
