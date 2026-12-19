import GapImagesOfLieInverse.Article

namespace GapImagesOfLieInverse.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.l
  let _ := D.u
  rw [← D.f.map_lie]
  exact D.i _⟩

end GapImagesOfLieInverse.Proofs
