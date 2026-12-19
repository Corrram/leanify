import GapImagesOfLieIdealImage.Article

namespace GapImagesOfLieIdealImage.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.b
  let _ := D.u
  let _ := D.v
  exact LieHom.mem_idealRange D.f D.y⟩

end GapImagesOfLieIdealImage.Proofs
