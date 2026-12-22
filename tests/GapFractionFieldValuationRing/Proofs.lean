import GapFractionFieldValuationRing.Article

namespace GapFractionFieldValuationRing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,K,k,l,⟨d⟩,⟨v⟩,⟨f⟩,x⟩
  exact ValuationRing.mem_integer_iff A K x⟩

end GapFractionFieldValuationRing.Proofs
