import GapBooleanOrderIsomorphisms.Article

namespace GapBooleanOrderIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact ⟨(BddDistLat.Iso.mk (α := X) (β := Y) f).hom_inv_id, (BddDistLat.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact ⟨(BoolAlg.Iso.mk (α := X) (β := Y) f).hom_inv_id, (BoolAlg.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f⟩
  exact ⟨(CompleteLat.Iso.mk (α := X) (β := Y) f).hom_inv_id, (CompleteLat.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X,Y,f⟩
  exact ⟨(FinPartOrd.Iso.mk (α := X) (β := Y) f).hom_inv_id, (FinPartOrd.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

end GapBooleanOrderIsomorphisms.Proofs
