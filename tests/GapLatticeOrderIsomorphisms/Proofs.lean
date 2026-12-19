import GapLatticeOrderIsomorphisms.Article

namespace GapLatticeOrderIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact ⟨(Lat.Iso.mk (α := X) (β := Y) f).hom_inv_id, (Lat.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact ⟨(BddLat.Iso.mk (α := X) (β := Y) f).hom_inv_id, (BddLat.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f⟩
  exact ⟨(BddOrd.Iso.mk (α := X) (β := Y) f).hom_inv_id, (BddOrd.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X,Y,f⟩
  exact ⟨(DistLat.Iso.mk (α := X) (β := Y) f).hom_inv_id, (DistLat.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

end GapLatticeOrderIsomorphisms.Proofs
