import GapAdicCharacterCoordinates.Article

namespace GapAdicCharacterCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x⟩
  exact (PadicInt.continuousAddCharEquiv p (PadicInt p)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,x⟩
  exact (PadicInt.continuousAddCharEquiv_of_norm_mul p (PadicInt p)).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,⟨h⟩,r,hr⟩
  exact PadicInt.addChar_of_value_at_one_def hr⟩

end GapAdicCharacterCoordinates.Proofs
