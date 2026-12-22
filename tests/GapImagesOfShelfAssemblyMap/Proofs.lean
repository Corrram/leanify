import GapImagesOfShelfAssemblyMap.Article

namespace GapImagesOfShelfAssemblyMap.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  change D.f _ = _
  rw [D.h,D.h]⟩

end GapImagesOfShelfAssemblyMap.Proofs
