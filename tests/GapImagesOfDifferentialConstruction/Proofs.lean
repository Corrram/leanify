import GapImagesOfDifferentialConstruction.Article

namespace GapImagesOfDifferentialConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact D.d.leibniz D.y D.y⟩

end GapImagesOfDifferentialConstruction.Proofs
