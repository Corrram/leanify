import GapPretiltValuationLaws.Article

namespace GapPretiltValuationLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,K,k,a,v,p,⟨h⟩,x,y⟩
  exact ModP.preVal_add h x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,K,k,a,v,p,⟨h⟩,⟨d⟩,⟨u⟩,x,y⟩
  exact PreTilt.valAux_mul h x y⟩

end GapPretiltValuationLaws.Proofs
