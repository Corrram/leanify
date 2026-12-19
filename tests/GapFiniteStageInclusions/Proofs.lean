import GapFiniteStageInclusions.Article

namespace GapFiniteStageInclusions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.a
  let := Classical.typeDecidableEq (Submodule D.R D.M)
  exact congrArg (Sigma.mk D) (DFunLike.congr_fun (Module.fgSystem.equiv_comp_of D.N) D.v)⟩

end GapFiniteStageInclusions.Proofs
