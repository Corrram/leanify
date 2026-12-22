import GapImagesOfFreeGroupoidAssembly.Article

namespace GapImagesOfFreeGroupoidAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.q
  let _ := D.x
  exact D.h D.t⟩

end GapImagesOfFreeGroupoidAssembly.Proofs
