import GapImagesOfNormalFiniteIndexAdd.Article

namespace GapImagesOfNormalFiniteIndexAdd.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  exact D.h.conj_mem D.y D.y.property D.z⟩

end GapImagesOfNormalFiniteIndexAdd.Proofs
