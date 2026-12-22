import GapFreeYonedaRelations.Article

namespace GapFreeYonedaRelations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  exact congrArg (Sigma.mk D) D.M.toFreeYonedaCoproduct_fromFreeYonedaCoproduct⟩

end GapFreeYonedaRelations.Proofs
