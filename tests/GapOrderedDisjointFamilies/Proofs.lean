import GapOrderedDisjointFamilies.Article

namespace GapOrderedDisjointFamilies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,B,b,x,y⟩
  exact (OrderIso.sumComm A B).map_rel_iff⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,a,B,b,C,c,x,y⟩
  exact (OrderIso.sumAssoc A B C).map_rel_iff⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,a,B,b,x,y⟩
  exact (OrderIso.sumDualDistrib A B).map_rel_iff⟩

end GapOrderedDisjointFamilies.Proofs
