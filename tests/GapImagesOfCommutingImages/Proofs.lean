import GapImagesOfCommutingImages.Article

namespace GapImagesOfCommutingImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.p
  exact (D.h D.v D.w).eq⟩

end GapImagesOfCommutingImages.Proofs
