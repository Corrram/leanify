import GapFreeAbelianCoefficientVectors.Article

namespace GapFreeAbelianCoefficientVectors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (Sigma.mk D.1) (map_add (FreeAbelianGroup.equivFinsupp D.1) D.2.1 D.2.2)⟩

end GapFreeAbelianCoefficientVectors.Proofs
