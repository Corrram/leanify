import GapConnectedComplexRestrictions.Article

namespace GapConnectedComplexRestrictions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,h,K,L,t⟩
  exact (t.restrictionGEIso).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,h,K,L,t⟩
  exact (t.restrictionLEIso).inv_hom_id⟩

end GapConnectedComplexRestrictions.Proofs
