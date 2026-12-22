import GapPreorderingCarriers.Article

namespace GapPreorderingCarriers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  exact D.h⟩

end GapPreorderingCarriers.Proofs
