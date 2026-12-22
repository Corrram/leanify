import GapLexicographicSumComparisons.Article

namespace GapLexicographicSumComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,h,i,u,v⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,h,i,u,v⟩
  rfl⟩

end GapLexicographicSumComparisons.Proofs
