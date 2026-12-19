import GapArtinianResidueProducts.Article

namespace GapArtinianResidueProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,⟨k⟩,x⟩
  exact (IsArtinianRing.equivPi R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (IsArtinianRing.quotNilradicalEquivPi R).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨h⟩,m,x⟩
  exact (IsArtinianRing.quotNilradicalPowEquivPi R m).symm_apply_apply x⟩

end GapArtinianResidueProducts.Proofs
