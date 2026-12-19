import GapPresentedDirectSumValues.Article

namespace GapPresentedDirectSumValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.d
  let := D.m
  let := D.a
  let := D.y
  let := D.u
  exact congrArg (Sigma.mk D) ((Module.Relations.Solution.IsPresentation.directSum.isRepresentationCore (fun i => (D.P i).toIsPresentation)).desc_var D.v D.g)⟩

end GapPresentedDirectSumValues.Proofs
