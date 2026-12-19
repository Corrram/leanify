import GapRegularWreathCoordinates.Article

namespace GapRegularWreathCoordinates.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨D,d,Q,q,x⟩
  exact (RegularWreathProduct.equivProd D Q).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨D,d,Q,q,f,h,x⟩
  exact (RegularWreathProduct.congr f h).symm_apply_apply x⟩

end GapRegularWreathCoordinates.Proofs
