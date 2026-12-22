import GapPolynomialEndomorphismAction.Article

namespace GapPolynomialEndomorphismAction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.n
  exact congrArg (Sigma.mk D) ((Module.AEval'.of_symm_X_smul D.f) ((Module.AEval'.of D.f) D.x))⟩

end GapPolynomialEndomorphismAction.Proofs
