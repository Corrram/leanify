import GapImagesOfShortSplittingAssembly.Article

namespace GapImagesOfShortSplittingAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.p
  change CategoryTheory.CategoryStruct.comp D.r (CategoryTheory.CategoryStruct.comp D.S.f (CategoryTheory.CategoryStruct.comp D.r D.S.f)) = _
  rw [← CategoryTheory.Category.assoc D.S.f D.r, D.i, CategoryTheory.Category.id_comp]⟩

end GapImagesOfShortSplittingAssembly.Proofs
