import GapModulePresheafColimitLegs.Article

namespace GapModulePresheafColimitLegs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let := D.a
  exact congrArg (Sigma.mk D) ((PresheafOfModules.isColimitColimitCocone D.F).fac D.t D.j)⟩

end GapModulePresheafColimitLegs.Proofs
