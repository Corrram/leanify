import GapAddOreUnitLaws.Article

namespace GapAddOreUnitLaws.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,x⟩
  exact (AddOreLocalization.numeratorAddUnit x).val_neg⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,x⟩
  exact one_nsmul x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,x⟩
  exact zero_add x⟩

end GapAddOreUnitLaws.Proofs
