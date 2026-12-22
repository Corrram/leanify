import GapFreeProductsOfCyclicGroups.Article

namespace GapFreeProductsOfCyclicGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (Sigma.mk D.1) (freeGroupEquivCoprodI.symm_apply_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact congrArg (Sigma.mk D.1) (freeGroupEquivCoprodI.apply_symm_apply D.2)⟩

end GapFreeProductsOfCyclicGroups.Proofs
