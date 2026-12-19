import GapCompleteChainBounds.Article

namespace GapCompleteChainBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,c⟩
  exact isLUB_sSup _⟩

end GapCompleteChainBounds.Proofs
