import GapFractionalIdealModules.Article

namespace GapFractionalIdealModules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,U,⟨h⟩,x⟩
  exact (FractionalIdeal.unitsMulEquivSubmodule (S := U) (P := S)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,U,⟨h⟩,⟨k⟩,I,x⟩
  exact (FractionalIdeal.equivNumOfIsLocalization I).symm_apply_apply x⟩

end GapFractionalIdealModules.Proofs
