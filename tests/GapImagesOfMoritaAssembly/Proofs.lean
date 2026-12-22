import GapImagesOfMoritaAssembly.Article

namespace GapImagesOfMoritaAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  let _ := D.a
  let _ := D.c
  let _ := D.b
  let _ := D.d
  exact D.e.functor.map_id D.X⟩

end GapImagesOfMoritaAssembly.Proofs
