import GapWordScalarAugmentations.Article

namespace GapWordScalarAugmentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  apply congrArg (Sigma.mk D)
  exact (congrArg (FreeAlgebra.algebraMapInv (R := D.R) (X := D.X)) ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := D.R) (X := D.X)).symm.commutes D.c)).trans (FreeAlgebra.algebraMap_leftInverse D.c)⟩

end GapWordScalarAugmentations.Proofs
