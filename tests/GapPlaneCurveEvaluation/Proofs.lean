import GapPlaneCurveEvaluation.Article

namespace GapPlaneCurveEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  exact congrArg (Sigma.mk D) (AdjoinRoot.evalEval_mk D.h D.q)⟩

end GapPlaneCurveEvaluation.Proofs
