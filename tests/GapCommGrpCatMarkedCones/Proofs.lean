import GapCommGrpCatMarkedCones.Article

namespace GapCommGrpCatMarkedCones.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) ((CommGrpCat.limitConeIsLimit D.F).fac D.t D.j)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) ((AddCommGrpCat.limitConeIsLimit D.F).fac D.t D.j)⟩

end GapCommGrpCatMarkedCones.Proofs
