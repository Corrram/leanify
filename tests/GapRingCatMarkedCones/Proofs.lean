import GapRingCatMarkedCones.Article

namespace GapRingCatMarkedCones.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) ((RingCat.limitConeIsLimit D.F).fac D.t D.j)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.a
  exact congrArg (Sigma.mk D) ((CommRingCat.limitConeIsLimit D.F).fac D.t D.j)⟩

end GapRingCatMarkedCones.Proofs
