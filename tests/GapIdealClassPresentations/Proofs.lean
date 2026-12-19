import GapIdealClassPresentations.Article

namespace GapIdealClassPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (ClassGroup.equivPic R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (@MulEquiv.toEquiv _ _ (_) (_) (ClassGroup.mulEquivUnitsSubmoduleQuotRange (R := R))).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨h⟩,S,s,⟨k⟩,f,x⟩
  exact (ClassGroup.mulEquiv f).symm_apply_apply x⟩

end GapIdealClassPresentations.Proofs
