import GapCorrectedContinuants.Article

namespace GapCorrectedContinuants.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.k
  let := D.o
  apply congrArg (Sigma.mk D)
  unfold GenContFract.compExactValue
  rw [ite_eq_right D.h]⟩

end GapCorrectedContinuants.Proofs
