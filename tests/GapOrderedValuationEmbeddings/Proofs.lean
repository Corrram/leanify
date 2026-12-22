import GapOrderedValuationEmbeddings.Article

namespace GapOrderedValuationEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,v,h⟩
  exact Valuation.RankOne.strictMono v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,v,h⟩
  exact h.rankLeOneStruct.strictMono⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,v,⟨h⟩⟩
  exact Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono v⟩

end GapOrderedValuationEmbeddings.Proofs
