import GapOrderedRingMapDescriptions.Article

namespace GapOrderedRingMapDescriptions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.s
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) (OrderRingHom.copy_eq D.e.toOrderRingHom D.f D.h)⟩

end GapOrderedRingMapDescriptions.Proofs
