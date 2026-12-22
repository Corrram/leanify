import GapImagesOfDiscreteUniformizer.Article

namespace GapImagesOfDiscreteUniformizer.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.g
  let _ := D.d
  exact D.h.val_lt_one⟩

end GapImagesOfDiscreteUniformizer.Proofs
