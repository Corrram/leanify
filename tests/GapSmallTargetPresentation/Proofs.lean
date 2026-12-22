import GapSmallTargetPresentation.Article

namespace GapSmallTargetPresentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.a
  let := D.y
  let := D.u
  exact congrArg (Sigma.mk D) ((Module.Relations.Solution.IsPresentationCore.down.{1,0} D.H).desc_var D.v D.g)⟩

end GapSmallTargetPresentation.Proofs
