import GapModuleTransitionPairs.Article

namespace GapModuleTransitionPairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.o
  let := D.d
  let := D.m
  let := D.a
  apply congrArg (Sigma.mk D)
  exact (AddCon.eq (Module.DirectLimit.moduleCon D.f).toAddCon).mpr (.of _ _ D.h)⟩

end GapModuleTransitionPairs.Proofs
