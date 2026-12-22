import GapPresentedCokernelValues.Article

namespace GapPresentedCokernelValues.Proofs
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
  exact congrArg (Sigma.mk D) ((Module.Presentation.cokernelSolution.isPresentationCore D.P (Module.Presentation.CokernelData.ofSection D.P D.f D.z D.s D.hs) D.hz).desc_var D.v D.g)⟩

end GapPresentedCokernelValues.Proofs
