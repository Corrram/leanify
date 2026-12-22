import GapTruncatedSetSupports.Article

namespace GapTruncatedSetSupports.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,s,x⟩
  intro y
  rfl⟩

end GapTruncatedSetSupports.Proofs
