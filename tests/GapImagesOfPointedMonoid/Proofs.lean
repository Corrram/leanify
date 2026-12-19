import GapImagesOfPointedMonoid.Article

namespace GapImagesOfPointedMonoid.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  intro h k
  apply div_eq_one.mp
  exact D.p h (by rw [inv_div]; exact k)⟩

end GapImagesOfPointedMonoid.Proofs
