import GapMonicHornerValues.Article

namespace GapMonicHornerValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  exact congrArg (Sigma.mk D) (certifiedHornerValue D.v D.p).property⟩

end GapMonicHornerValues.Proofs
