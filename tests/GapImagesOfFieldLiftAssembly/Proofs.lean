import GapImagesOfFieldLiftAssembly.Article

namespace GapImagesOfFieldLiftAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.u
  let _ := D.k
  let _ := D.uK
  exact map_mul D.f D.y D.z⟩

end GapImagesOfFieldLiftAssembly.Proofs
