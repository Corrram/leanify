import GapRegularAssociateClasses.Article

namespace GapRegularAssociateClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.m
  let := D.u
  exact congrArg (Sigma.mk D) (associatesEquivOfUniqueUnits.apply_symm_apply D.a)⟩

end GapRegularAssociateClasses.Proofs
