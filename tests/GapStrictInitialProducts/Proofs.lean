import GapStrictInitialProducts.Article

namespace GapStrictInitialProducts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,⟨h⟩,⟨k⟩,a⟩
  exact (mulIsInitial X a).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,⟨h⟩,⟨k⟩,a⟩
  exact (isInitialMul X a).inv_hom_id⟩

end GapStrictInitialProducts.Proofs
