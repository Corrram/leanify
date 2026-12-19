import GapFreeOrderAdjunctions.Article

namespace GapFreeOrderAdjunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact latToBddLatForgetAdjunction.left_triangle_components X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X
  exact preordToPartOrdForgetAdjunction.left_triangle_components X⟩

end GapFreeOrderAdjunctions.Proofs
