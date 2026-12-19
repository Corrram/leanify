import GapImagesOfModulePresentation.Article

namespace GapImagesOfModulePresentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.m
  let _ := D.u
  exact D.s.π_relation D.j⟩

end GapImagesOfModulePresentation.Proofs
