import GapModulePresheafLimitLegs.Article

namespace GapModulePresheafLimitLegs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let := D.a
  exact congrArg (Sigma.mk D) ((PresheafOfModules.isLimitLimitCone D.F).fac D.t D.j)⟩

end GapModulePresheafLimitLegs.Proofs
