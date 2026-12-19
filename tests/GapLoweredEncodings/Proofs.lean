import GapLoweredEncodings.Article

namespace GapLoweredEncodings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact EncodedSmallModelEquiv.symm_apply_apply x⟩

end GapLoweredEncodings.Proofs
