import GapImagesOfTensorSignsAssembly.Article

namespace GapImagesOfTensorSignsAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  exact D.h _ _ (D.l _ _ _ D.k)⟩

end GapImagesOfTensorSignsAssembly.Proofs
