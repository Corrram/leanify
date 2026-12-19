import GapBasedGroupCoproducts.Article

namespace GapBasedGroupCoproducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.g
  exact congrArg (Sigma.mk D.1) ((Monoid.CoprodI.FreeGroupBasis.coprodI D.1.B).repr.symm_apply_apply D.2)⟩

end GapBasedGroupCoproducts.Proofs
