import GapImagesOfLieLeibniz.Article

namespace GapImagesOfLieLeibniz.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.l
  let _ := D.u
  exact (sub_eq_iff_eq_add.mp (D.h _ _).symm).symm⟩

end GapImagesOfLieLeibniz.Proofs
