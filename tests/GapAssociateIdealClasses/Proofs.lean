import GapAssociateIdealClasses.Article

namespace GapAssociateIdealClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (Ideal.associatesEquivIsPrincipal R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (Ideal.associatesMulEquivIsPrincipal R).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (Ideal.associatesNonZeroDivisorsEquivIsPrincipal R).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (Ideal.associatesNonZeroDivisorsMulEquivIsPrincipal R).symm_apply_apply x⟩

end GapAssociateIdealClasses.Proofs
