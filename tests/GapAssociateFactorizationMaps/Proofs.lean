import GapAssociateFactorizationMaps.Article

namespace GapAssociateFactorizationMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,⟨u⟩,x⟩
  exact Associates.factors_prod x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,⟨u⟩,x,⟨h⟩⟩
  exact Associates.factors_mk x h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨d⟩,⟨u⟩,p,x,y,⟨h⟩,⟨i⟩,⟨j⟩⟩
  classical
  exact Associates.count_mul i j h⟩

end GapAssociateFactorizationMaps.Proofs
