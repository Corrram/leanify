import GapGroupIsomorphismConversions.Article

namespace GapGroupIsomorphismConversions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,e,x⟩
  exact (e.groupIsoToMulEquiv).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y⟩
  exact (mulEquivIsoCommGroupIso (X := X) (Y := Y)).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y⟩
  exact (addEquivIsoAddCommGroupIso (X := X) (Y := Y)).hom_inv_id⟩

end GapGroupIsomorphismConversions.Proofs
