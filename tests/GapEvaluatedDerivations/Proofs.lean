import GapEvaluatedDerivations.Article

namespace GapEvaluatedDerivations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.a
  let := D.u
  let := D.m
  let := D.s
  let := D.t
  let := D.i
  exact congrArg (Sigma.mk D) (Derivation.compAEval_eq D.x D.d D.p)⟩

end GapEvaluatedDerivations.Proofs
