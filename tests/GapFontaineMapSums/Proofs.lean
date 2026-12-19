import GapFontaineMapSums.Article

namespace GapFontaineMapSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,p,⟨h⟩,n,x,y⟩
  exact map_add (WittVector.ghostComponentModPPow (R := R) (p := p) n) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,p,⟨h⟩,⟨u⟩,⟨c⟩,n,x,y⟩
  exact map_add (WittVector.fontaineThetaModPPow R p n) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,p,⟨h⟩,⟨u⟩,⟨c⟩,x,y⟩
  exact map_add (WittVector.fontaineTheta R p) x y⟩

end GapFontaineMapSums.Proofs
