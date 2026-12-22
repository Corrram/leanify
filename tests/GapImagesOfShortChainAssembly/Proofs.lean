import GapImagesOfShortChainAssembly.Article

namespace GapImagesOfShortChainAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.c
  let _ := D.z
  change CategoryTheory.CategoryStruct.comp D.A.f (CategoryTheory.CategoryStruct.comp D.g D.B.g) = _
  rw [D.t, ← CategoryTheory.Category.assoc, D.A.zero, CategoryTheory.Limits.zero_comp]⟩

end GapImagesOfShortChainAssembly.Proofs
