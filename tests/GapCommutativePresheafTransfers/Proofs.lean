import GapCommutativePresheafTransfers.Article

namespace GapCommutativePresheafTransfers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let := D.a
  exact congrArg (Sigma.mk D) ((PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction.{0} D.f).homEquiv_unit D.M D.N D.g)⟩

end GapCommutativePresheafTransfers.Proofs
