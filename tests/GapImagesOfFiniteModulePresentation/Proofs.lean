import GapImagesOfFiniteModulePresentation.Article

namespace GapImagesOfFiniteModulePresentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact Submodule.Quotient.mk_eq_zero D.S⟩

end GapImagesOfFiniteModulePresentation.Proofs
