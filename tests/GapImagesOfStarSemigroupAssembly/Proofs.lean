import GapImagesOfStarSemigroupAssembly.Article

namespace GapImagesOfStarSemigroupAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.s
  exact D.h (D.S.mul_mem D.y.property D.z.property)⟩

end GapImagesOfStarSemigroupAssembly.Proofs
