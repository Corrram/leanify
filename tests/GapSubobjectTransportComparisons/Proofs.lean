import GapSubobjectTransportComparisons.Article

namespace GapSubobjectTransportComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,x⟩
  exact ((Subobject.mapIso f).unitIso.app x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,x⟩
  exact ((Subobject.mapIsoToOrderIso f).toEquiv).symm_apply_apply x⟩

end GapSubobjectTransportComparisons.Proofs
