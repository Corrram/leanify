import GapUniquePairFibers.Article

namespace GapUniquePairFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact UniquePairFiberEquiv.symm_apply_apply x⟩

end GapUniquePairFibers.Proofs
