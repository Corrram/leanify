import GapAdicReductionSums.Article

namespace GapAdicReductionSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,n,x,y⟩
  exact map_add (PadicInt.toZModPow n) x y⟩

end GapAdicReductionSums.Proofs
