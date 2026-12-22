import GapPresheafDoublePullback.Article

namespace GapPresheafDoublePullback.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) ((PresheafOfModules.pullbackComp.{0} D.f D.g).hom.naturality D.h)⟩

end GapPresheafDoublePullback.Proofs
