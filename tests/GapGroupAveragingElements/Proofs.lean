import GapGroupAveragingElements.Article

namespace GapGroupAveragingElements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,d,h,z⟩
  exact GroupAlgebra.mul_average_left R G z⟩

end GapGroupAveragingElements.Proofs
