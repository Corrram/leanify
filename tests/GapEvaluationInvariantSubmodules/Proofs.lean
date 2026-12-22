import GapEvaluationInvariantSubmodules.Article

namespace GapEvaluationInvariantSubmodules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.r
  let := D.1.a
  let := D.1.b
  let := D.1.m
  let := D.1.n
  let := D.1.p
  let := D.1.s
  exact congrArg (Sigma.mk D.1) ((Module.AEval.mapSubmodule D.1.R D.1.M D.1.x).symm_apply_apply D.2)⟩

end GapEvaluationInvariantSubmodules.Proofs
