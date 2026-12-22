import GapGroupAlgebraUnitMaps.Article

namespace GapGroupAlgebraUnitMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,x⟩
  exact (Rep.unitIsoAddEquiv (V := A)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,M,x⟩
  exact (Rep.counitIsoAddEquiv (M := M)).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply (Rep.unitIso A) x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,G,g,A,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply (Rep.ActionToRep_RepToAction R G A) x⟩

end GapGroupAlgebraUnitMaps.Proofs
