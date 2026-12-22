import GapLexicographicAlternativeOrders.Article

namespace GapLexicographicAlternativeOrders.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,B,b,C,c,x,y⟩
  exact (OrderIso.sumLexAssoc A B C).map_rel_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,a,B,b,x,y⟩
  exact (OrderIso.sumLexDualAntidistrib A B).map_rel_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,a,x,y⟩
  exact ((OrderIso.emptySumLex (α := A) (β := Empty))).map_rel_iff⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,a,x,y⟩
  exact ((OrderIso.sumLexEmpty (α := A) (β := Empty))).map_rel_iff⟩

end GapLexicographicAlternativeOrders.Proofs
