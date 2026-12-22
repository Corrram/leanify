import GapIndexedAntidiagonals.Article

namespace GapIndexedAntidiagonals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ _ p
  exact congrArg Prod.fst (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.apply_symm_apply (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd p).swap)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ _ p
  exact congrArg Prod.fst (Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd.apply_symm_apply (Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd p).swap)⟩

end GapIndexedAntidiagonals.Proofs
