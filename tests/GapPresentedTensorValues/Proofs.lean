import GapPresentedTensorValues.Article

namespace GapPresentedTensorValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  let := D.y
  let := D.u
  exact congrArg (Sigma.mk D) ((Module.Relations.Solution.isPresentationCoreTensor D.P.toIsPresentation D.Q.toIsPresentation).desc_var D.v D.g)⟩

end GapPresentedTensorValues.Proofs
