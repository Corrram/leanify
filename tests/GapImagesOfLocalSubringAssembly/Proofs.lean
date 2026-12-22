import GapImagesOfLocalSubringAssembly.Article

namespace GapImagesOfLocalSubringAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.s
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self D.y⟩

end GapImagesOfLocalSubringAssembly.Proofs
