import GapAddCongruenceProducts.Article

namespace GapAddCongruenceProducts.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,a,r⟩
  exact (AddCon.gi M).l_u_eq r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,a,I,r,x,y⟩
  exact Iff.rfl⟩

end GapAddCongruenceProducts.Proofs
