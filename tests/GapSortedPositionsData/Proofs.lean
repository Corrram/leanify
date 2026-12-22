import GapSortedPositionsData.Article

namespace GapSortedPositionsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro p s i ⟨rfl,rfl⟩
  rfl⟩

end GapSortedPositionsData.Proofs
