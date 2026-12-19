import GapTwoSidedJacobsonIdeals.Article

namespace GapTwoSidedJacobsonIdeals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I⟩
  exact TwoSidedIdeal.asIdeal_jacobson I⟩

end GapTwoSidedJacobsonIdeals.Proofs
