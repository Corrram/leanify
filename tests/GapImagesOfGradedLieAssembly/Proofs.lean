import GapImagesOfGradedLieAssembly.Article

namespace GapImagesOfGradedLieAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.l
  let _ := D.a
  let _ := D.b
  let _ := D.d
  exact D.d.left_inv D.y⟩

end GapImagesOfGradedLieAssembly.Proofs
