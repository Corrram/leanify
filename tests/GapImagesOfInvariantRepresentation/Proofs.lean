import GapImagesOfInvariantRepresentation.Article

namespace GapImagesOfInvariantRepresentation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.t (D.h D.w D.y.property)⟩

end GapImagesOfInvariantRepresentation.Proofs
