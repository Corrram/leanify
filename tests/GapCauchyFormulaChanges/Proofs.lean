import GapCauchyFormulaChanges.Article

namespace GapCauchyFormulaChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.k
  let := D.l
  let := D.s
  exact congrArg (Sigma.mk D) (CauSeq.ext D.h)⟩

end GapCauchyFormulaChanges.Proofs
